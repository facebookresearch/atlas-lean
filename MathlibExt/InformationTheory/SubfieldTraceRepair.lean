/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Repairing one erased Reed–Solomon symbol with subfield traces

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140.
The source defines the full evaluation code and describes its distance and list-decodability. The
trace repair, its degree condition and subfield bandwidth accounting are proved here, not stated
by the proposition. -/

@[expose] public section

namespace InformationTheory.TraceRepair

open Module Polynomial Finset
variable {K E I J : Type*} [Field K] [Field E] [Algebra K E]
variable [FiniteDimensional K E] [Algebra.IsSeparable K E] [Fintype I] [DecidableEq I] [Fintype J]

/-- **Reconstruct from the traces against an extension basis.**
For a finite separable field extension and a basis $b$, the input is one base-field symbol
per basis element. Use these as coordinates in the trace-dual basis. Nondegeneracy of the
trace pairing is needed here; an arbitrary inseparable extension is not assumed to work.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139; the trace-dual reconstruction map is introduced here for repair. -/
noncomputable def recover (b : Basis I K E) (r : I → K) : E := b.traceDual.equivFun.symm r

/-- **Reconstruction is equivalent to every target trace equation.**
The candidate $z$ equals the decoded value exactly when $r_i$ equals the trace of $b_i z$
for all basis elements. Thus these coordinates determine the whole extension symbol,
including when its trace against the multiplier one happens to be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15, p. 140; this trace-pairing equivalence is derived here, not a consequence about decoding distance in the source. -/
theorem recover_eq (b : Basis I K E) (r : I → K) (z : E) :
    recover b r = z ↔ ∀ i, r i = Algebra.trace K E (b i * z) := by
  rw [recover, LinearEquiv.symm_apply_eq, funext_iff]; simp [Basis.equivFun_apply, mul_comm]

/-- **Linear repair iff the implied rows are extension-linear dual checks.**
For a finite separable field extension $E/K$, represent a codeword as the erased symbol and its
surviving coordinates. Helper $j$ sends $d_j$ traces against specified multipliers $g_{jh}$. For
an extension basis $b$, combine these answers by fixed base-field coefficients $A_{ijh}$ and
negate to obtain the traces at the target. This decoder works on an $E$-linear code exactly when
its implied parity rows annihilate that code. The converse uses closure under *extension*
scalars.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; this dual-check criterion for specified linear traces and recombinations is a local result. -/
theorem criterion (C : Submodule E (E × (J → E))) (b : Basis I K E) (d : J → ℕ)
    (g : ∀ j, Fin (d j) → E) (A : I → ∀ j, Fin (d j) → K) :
    (∀ c ∈ C, recover b (fun i ↦ -∑ j, ∑ h, A i j h * Algebra.trace K E (g j h * c.2 j)) = c.1) ↔
    ∀ c ∈ C, ∀ i, b i * c.1 + ∑ j, (∑ h, A i j h • g j h) * c.2 j = 0 := by
  let row (i : I) (c : E × (J → E)) := b i * c.1 + ∑ j, (∑ h, A i j h • g j h) * c.2 j
  have eq (c : E × (J → E)) : recover b (fun i ↦ -∑ j, ∑ h,
      A i j h * Algebra.trace K E (g j h * c.2 j)) = c.1 ↔
      ∀ i, Algebra.trace K E (row i c) = 0 := by
    rw [recover_eq]; simp only [row, map_add, map_sum, sum_mul, Algebra.smul_mul_assoc, map_smul,
      smul_eq_mul]; exact forall_congr' fun i ↦ by constructor <;> intro h <;> linear_combination -h
  constructor
  · intro H c hc i; apply (traceForm_nondegenerate K E).1; intro z
    have h := (eq _).mp (H _ (C.smul_mem z hc)) i
    change Algebra.trace K E (row i c * z) = 0
    let M j := ∑ l, A i j l • g j l
    have scale : row i c * z = row i (z • c) := by
      change (b i * c.1 + ∑ j, M j * c.2 j) * z = b i * (z * c.1) + ∑ j, M j * (z * c.2 j)
      rw [add_mul, sum_mul]; simp only [mul_assoc, mul_comm]
    rwa [scale]
  · intro H c hc; apply (eq c).mpr; intro i; rw [show row i c = 0 from H c hc i, map_zero]

/-- **Each helper transmits only a basis of its check multipliers.**
For a finite separable field extension $E/K$ and a set of dual rows indexed by a target basis,
take at helper $j$ the base-field span of its column. Using the traces against a basis of that
span suffices for exact repair; the helper sends its column rank in base-field symbols, not one
entire extension symbol per check. A zero column sends no symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15, p. 140; this rank-based helper bandwidth is proved here for linear repair, not asserted by the evaluation-code proposition. -/
theorem column_scheme (C : Submodule E (E × (J → E))) (b : Basis I K E) (H : I → J → E)
    (checks : ∀ c ∈ C, ∀ i, b i * c.1 + ∑ j, H i j * c.2 j = 0) :
    let S := fun j ↦ Submodule.span K (Set.range fun i ↦ H i j)
    let d := fun j ↦ finrank K (S j)
    ∃ (g : ∀ j, Fin (d j) → E) (A : I → ∀ j, Fin (d j) → K), ∀ c ∈ C,
      recover b (fun i ↦ -∑ j, ∑ h, A i j h * Algebra.trace K E (g j h * c.2 j)) = c.1 := by
  intro S d; let B j := finBasis K (S j)
  let col i j : S j := ⟨H i j, Submodule.subset_span ⟨i, rfl⟩⟩
  let A i j := (B j).equivFun (col i j)
  refine ⟨fun j h ↦ (B j h).val, A, (criterion C b d _ A).mpr ?_⟩
  intro c hc i; convert checks c hc i using 2; apply sum_congr rfl; intro j _
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg (fun z : S j ↦ z.val * c.2 j) ((B j).sum_equivFun (col i j))

omit [Fintype I] [DecidableEq I] in
/-- **Every ordinary linear repair scheme supplies low-rank dual columns.**
For a finite separable field extension $E/K$, allow arbitrary base-linear scalar queries on the
individual helpers and an arbitrary base-linear reconstruction from their combined answers. If it
recovers the erased symbol on an extension-linear code, there are dual rows with the chosen
target basis and column ranks at most the numbers of answers. Together with `column_scheme` this
gives necessity and sufficiency for per-helper bandwidth budgets (unused slots need not be sent).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15, p. 140;
this converse for linear repair is derived from the trace pairing and code linearity here, not
from the distance statement. -/
theorem necessary [Finite I] (C : Submodule E (E × (J → E))) (b : Basis I K E) (d : J → ℕ)
    (enc : ∀ j, Fin (d j) → E →ₗ[K] K) (dec : (∀ j, Fin (d j) → K) →ₗ[K] E)
    (ok : ∀ c ∈ C, dec (fun j h ↦ enc j h (c.2 j)) = c.1) : ∃ H : I → J → E,
    (∀ c ∈ C, ∀ i, b i * c.1 + ∑ j, H i j * c.2 j = 0) ∧
    ∀ j, finrank K (Submodule.span K (Set.range fun i ↦ H i j)) ≤ d j := by
  classical
  let := Fintype.ofFinite I
  let T := (Algebra.traceForm K E).toDual (traceForm_nondegenerate K E)
  let g j h := T.symm (enc j h)
  have tr j h z : Algebra.trace K E (g j h * z) = enc j h z :=
    congrArg (fun l : E →ₗ[K] K ↦ l z) (T.apply_symm_apply (enc j h))
  let B := Pi.basis fun j ↦ Pi.basisFun K (Fin (d j))
  let A i j h := -Algebra.trace K E (b i * dec (B ⟨j, h⟩))
  let H i j := ∑ h, A i j h • g j h
  refine ⟨H, (criterion C b d g A).mp ?_, ?_⟩
  · intro c hc; apply (recover_eq ..).mpr; intro i; let y j h := enc j h (c.2 j)
    have ex := congrArg (fun z ↦ Algebra.trace K E (b i * dec z)) (B.sum_repr y)
    rw [ok c hc] at ex
    simp only [map_sum, map_smul, mul_sum, Algebra.mul_smul_comm, smul_eq_mul] at ex
    simp only [B, Pi.basis_repr, Pi.basisFun_repr, Fintype.sum_sigma] at ex
    simp only [A, tr, neg_mul, sum_neg_distrib, neg_neg]
    simpa only [mul_comm, y, B] using ex
  · intro j; let S := Submodule.span K (Set.range (g j))
    have sub : Submodule.span K (Set.range fun i ↦ H i j) ≤ S := by
      apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩; apply S.sum_mem
      exact fun h _ ↦ S.smul_mem _ (Submodule.subset_span ⟨h, rfl⟩)
    apply (Submodule.finrank_mono sub).trans
    apply (finrank_span_le_card (Set.range (g j))).trans
    rw [Set.toFinset_range]; exact card_image_le.trans_eq (by simp)

/-- **The trace protocol uses only base-linear helper and decoder maps.**
For a finite separable field extension $E/K$ and fixed multipliers and combining coefficients,
realize the reconstruction in `criterion` by linear maps on each helper symbol and on the
complete vector of answers. Thus column ranks achieved by `column_scheme` are bandwidths for
ordinary linear repair, without permitting nonlinear processing in the sufficiency direction.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139; these base-linear protocol maps are established here beyond the source's evaluation map. -/
theorem linear_maps (b : Basis I K E) (d : J → ℕ) (g : ∀ j, Fin (d j) → E)
    (A : I → ∀ j, Fin (d j) → K) : ∃ (enc : ∀ j, Fin (d j) → E →ₗ[K] K)
    (dec : (∀ j, Fin (d j) → K) →ₗ[K] E), (∀ j h z, enc j h z = Algebra.trace K E (g j h * z)) ∧
      ∀ y, dec y = recover b (fun i ↦ -∑ j, ∑ h, A i j h * y j h) := by
  let w (i : I) : (∀ j, Fin (d j) → K) →ₗ[K] K :=
    -∑ j, ∑ h, A i j h • ((LinearMap.proj h : (Fin (d j) → K) →ₗ[K] K).comp
      (LinearMap.proj j : (∀ j, Fin (d j) → K) →ₗ[K] (Fin (d j) → K)))
  refine ⟨fun j h ↦ Algebra.traceForm K E (g j h),
    b.traceDual.equivFun.symm.toLinearMap.comp (LinearMap.pi w), fun _ _ _ ↦ rfl, ?_⟩
  intro y; simp [recover, w, smul_eq_mul]

variable (K) [Fintype K] [Fintype E]

/-- **Divided trace polynomial, regular at the erased site.**
For $q=|K|$ and extension degree $t$, sum the monomials $u^{q^j}(X-a)^{q^j-1}$ over
$0\le j<t$. This is a polynomial rather than a rational expression with an undefined value
at $a$. Its value there is $u$. Away from $a$ it is the embedded trace of $u(x-a)$ divided
by $x-a$, so all helper multipliers lie on one base-field line.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139;
the source uses all field elements as evaluation sites. This trace check polynomial is constructed
here for single-erasure repair. -/
noncomputable def checkPoly (a u : E) : E[X] := ∑ j ∈ range (finrank K E),
  C (u ^ (Fintype.card K ^ j)) * (X - C a) ^ (Fintype.card K ^ j - 1)

omit [Algebra.IsSeparable K E] in
/-- **Degree and evaluations of the repair checks.**
The degree bound is $q^{t-1}-1=|E|/q-1$, including degree one extensions. At the missing
point all positive Frobenius indices contribute zero; at any surviving site the product
with $x-a$ equals the embedded base-field trace. No prime-field restriction is imposed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140; these degree and trace identities for the repair family are derived here. -/
theorem profile (a u : E) : (checkPoly K a u).natDegree ≤ Fintype.card E / Fintype.card K - 1 ∧
    (checkPoly K a u).eval a = u ∧ ∀ x, x ≠ a → (checkPoly K a u).eval x =
      algebraMap K E (Algebra.trace K E (u * (x - a))) / (x - a) := by
  let q := Fintype.card K; let t := finrank K E
  have hq : 1 < q := Fintype.one_lt_card; have ht : 0 < t := finrank_pos
  have ratio : Fintype.card E / q = q ^ (t - 1) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), ← Nat.pow_pred_mul ht,
      Nat.mul_div_cancel _ (by omega)]
  constructor
  · rw [ratio]; apply natDegree_sum_le_of_forall_le; intro j hj
    apply (natDegree_C_mul_le ..).trans; rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have hjt : j ≤ t - 1 := by have := mem_range.mp hj; omega
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega : 0 < q) hjt) _
  · constructor
    · rw [checkPoly, eval_finsetSum, sum_eq_single 0]
      · simp
      · intro j hj ne; have pos : 1 < Fintype.card K ^ j := Nat.one_lt_pow ne hq
        simp [show Fintype.card K ^ j - 1 ≠ 0 by omega]
      · simp [show 0 < finrank K E from ht]
    · intro x hx; apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
      rw [FiniteField.algebraMap_trace_eq_sum_pow, Nat.card_eq_fintype_card, checkPoly,
        eval_finsetSum, sum_mul]
      apply sum_congr rfl; intro j _
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, mul_pow]
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (by omega : 0 < q))]

private lemma eval_sum (P : E[X]) (h : P.natDegree < Fintype.card E - 1) : ∑ x, P.eval x = 0 := by
  simp_rw [eval_eq_sum_range]; rw [sum_comm]; apply sum_eq_zero; intro j hj
  have hjN : j < Fintype.card E - 1 := by have := mem_range.mp hj; omega
  rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one E j hjN, mul_zero]

omit [Algebra.IsSeparable K E] in
/-- **Full-field Reed–Solomon parity rows.**
Take messages of degree strictly below $k$ (the zero polynomial is also allowed
for $k=0$). Put $N=|E|$ and $q=|K|$. If $k+N/q\le N$, the products of the message with the
trace checks have degree below $N-1$, hence sum to zero over the *whole* evaluation field.
No puncturing or implicit column multipliers are allowed in this parity identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140;
the evaluation sites are the source's. The dual repair identities at this redundancy follow here
from finite-field power sums. -/
theorem dual_rows (a u : E) (k : ℕ) (f : E[X]) (hf : f.degree < k)
    (room : k + Fintype.card E / Fintype.card K ≤ Fintype.card E) :
    ∑ x : E, (checkPoly K a u).eval x * f.eval x = 0 := by
  by_cases hz : f = 0
  · simp [hz]
  have hdeg : f.natDegree < k := (natDegree_lt_iff_degree_lt hz).mpr hf
  have ratio : 0 < Fintype.card E / Fintype.card K := Nat.div_pos
    (Fintype.card_le_of_injective _ (FaithfulSMul.algebraMap_injective K E)) Fintype.card_pos
  have check := (profile K a u).1
  simpa only [eval_mul] using eval_sum (checkPoly K a u * f) (by
    have h := natDegree_mul_le (p := checkPoly K a u) (q := f); omega)

/-- **One transmitted subsymbol from a surviving site.**
For the erased abscissa $a$, helper $x\ne a$ sends the trace of its own stored value divided
by $x-a$. This base-field answer is the same for every check row; no other helper value,
erased value, message polynomial or interpolation is required by the helper.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139; this local trace query is defined for the repair scheme here, not for source encoding. -/
noncomputable def answer (a : E) (x : {x : E // x ≠ a}) (v : E) : K :=
  Algebra.trace K E (v / (x.val - a))

/-- **Decode a vector indexed only by surviving sites.**
From one returned base-field element at each $x\ne a$, form the target traces by the
negative sums weighted by $\operatorname{Tr}(b_i(x-a))$, and invert the trace coordinates.
Only the public coefficients depend on the chosen extension basis and erased position.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15, p. 140; the decoder here repairs a known erasure, not unknown errors addressed by distance guarantees. -/
noncomputable def repair (a : E) (b : Basis I K E) (y : {x : E // x ≠ a} → K) : E := by
  classical exact recover b (fun i ↦ -∑ x, Algebra.trace K E (b i * (x.val - a)) * y x)

/-- **Exact one-erasure repair at redundancy at least $N/q$.**
Let the $N$ stored extension symbols be evaluations at all elements of $E$, with messages
of degree less than $k$. When $k+N/q\le N$, the missing evaluation is recovered from one
base-field answer per survivor. This reads $N-1$ sites and sends $N-1$ individual $K$
symbols in total; downloading one whole $E$ symbol from each of those same sites would
send $(N-1)[E:K]$ subsymbols. No optimal bandwidth or decoding of other errors is claimed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139
and Proposition 5.15, p. 140; full-field evaluation and distance are from the source setting. The
subfield communication and exact repair are proved here. -/
theorem exact_repair (a : E) (b : Basis I K E) (f : E[X]) (k : ℕ) (hf : f.degree < k)
    (room : k + Fintype.card E / Fintype.card K ≤ Fintype.card E) :
    repair K a b (fun x ↦ answer K a x (f.eval x.val)) = f.eval a := by
  classical
  apply (recover_eq ..).mpr; intro i
  let P (x : E) := (checkPoly K a (b i)).eval x * f.eval x
  have total := (sum_erase_add univ P (mem_univ a)).trans (dual_rows K a (b i) k f hf room)
  rw [sum_subtype (p := fun x : E ↦ x ≠ a) (F := inferInstance) (univ.erase a)
    (fun x ↦ by simp) P] at total
  have h := congrArg (Algebra.trace K E) total
  simp only [map_zero, map_add, map_sum, P, (profile K a (b i)).2.1] at h
  have term (x : {x : E // x ≠ a}) :
      Algebra.trace K E ((checkPoly K a (b i)).eval x.val * f.eval x.val) =
      Algebra.trace K E (b i * (x.val - a)) * answer K a x (f.eval x.val) := by
    rw [(profile K a (b i)).2.2 x x.property]; unfold answer
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
  simp_rw [term] at h; linear_combination -h

omit [FiniteDimensional K E] [Algebra.IsSeparable K E] in
/-- **Exact helper multiplier space and finite bandwidth.**
At each surviving site, allowing all target multipliers $u\in E$ makes the values of the
check polynomials precisely the $K$-line through $(x-a)^{-1}$. Its dimension is one, not
merely at most one, since the trace is surjective for a finite separable extension. The
set of helpers has $N-1$ members; compare $K$-symbol traffic with full-symbol downloads.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15, pp. 139–140;
these exact column ranks and bandwidth counts belong to the repair construction here, not the
source. -/
theorem bandwidth (a : E) : Nat.card {x : E // x ≠ a} = Fintype.card E - 1 ∧
    ∀ x ≠ a, Set.range (fun u ↦ (checkPoly K a u).eval x) = (K ∙ (x - a)⁻¹ : Submodule K E) ∧
      finrank K (K ∙ (x - a)⁻¹ : Submodule K E) = 1 := by
  classical
  refine ⟨by simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl], ?_⟩
  intro x hx; refine ⟨?_, finrank_span_singleton (inv_ne_zero (sub_ne_zero.mpr hx))⟩
  ext z; change _ ↔ z ∈ (K ∙ (x - a)⁻¹ : Submodule K E)
  rw [Submodule.mem_span_singleton]; constructor
  · rintro ⟨u, rfl⟩; refine ⟨Algebra.trace K E (u * (x - a)), ?_⟩
    dsimp only; rw [(profile K a u).2.2 x hx, Algebra.smul_def, div_eq_mul_inv]
  · rintro ⟨c, rfl⟩; obtain ⟨v, hv⟩ := Algebra.trace_surjective K E c
    refine ⟨v / (x - a), ?_⟩; dsimp only
    rw [(profile K a _).2.2 x hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), hv,
      Algebra.smul_def, div_eq_mul_inv]

omit [Fintype I] [DecidableEq I] [FiniteDimensional K E] [Algebra.IsSeparable K E] in
/-- **Exact rank and total traffic for the selected basis checks.**
Using only the $t$ target basis multipliers still gives rank exactly one at every helper:
if they all vanished at $x$, their traces would force $x-a=0$. The column-rank sum is
therefore $N-1$ base symbols, versus $t(N-1)$ for uncoded whole-symbol transfers from
the same survivors. The comparison is not a lower bound for all repair schemes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139 and Proposition 5.15, p. 140; this bandwidth calculation for the displayed basis checks is derived here. -/
theorem basis_traffic [Finite I] (a : E) (b : Basis I K E) [DecidableEq E] :
    let S := fun x ↦ Submodule.span K (Set.range fun i ↦ (checkPoly K a (b i)).eval x)
    (∀ x ≠ a, S x = K ∙ (x - a)⁻¹) ∧
    (∑ x : {x : E // x ≠ a}, finrank K (S x.val)) = Fintype.card E - 1 ∧
    (∑ _x : {x : E // x ≠ a}, finrank K E) = (Fintype.card E - 1) * finrank K E := by
  classical
  let := Fintype.ofFinite I
  intro S; have eq (x : E) (ne : x ≠ a) : S x = K ∙ (x - a)⁻¹ := by
    have val i : (checkPoly K a (b i)).eval x = Algebra.trace K E (b i * (x - a)) • (x - a)⁻¹ := by
      rw [(profile K a _).2.2 x ne, Algebra.smul_def, div_eq_mul_inv]
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨_, (val i).symm⟩
    · apply (Submodule.span_singleton_le_iff_mem ..).mpr
      have ex : ∃ i, Algebra.trace K E (b i * (x - a)) ≠ 0 := by
        by_contra! H
        have h := (recover_eq b 0 (x - a)).mpr (fun i ↦ (H i).symm)
        simp [recover] at h; exact ne (sub_eq_zero.mp h.symm)
      obtain ⟨i, hi⟩ := ex; apply ((S x).smul_mem_iff hi).mp; rw [← val]
      exact Submodule.subset_span ⟨i, rfl⟩
  have card := (bandwidth K a).1; rw [Nat.card_eq_fintype_card] at card
  refine ⟨eq, ?_, by simp [card]⟩
  calc _ = ∑ _j : {x : E // x ≠ a}, (1 : ℕ) :=
         sum_congr (s₁ := univ) rfl (fun (j : {x : E // x ≠ a}) _ ↦
      (congrArg (fun M : Submodule K E ↦ finrank K M) (eq j.val j.property)).trans
        ((bandwidth K a).2 j.val j.property).2)
       _ = _ := by simp [card]

end InformationTheory.TraceRepair
