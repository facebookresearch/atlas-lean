/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MultilinearExtension
public import CSLibExt.Crypto.Protocols.PrivateInformationRetrievalSchemes
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Replicated retrieval by interpolation on a single affine line

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), pp. 272–273.
The exercise asks for a polylogarithmic-server scheme from Reed–Muller codes. The line
construction is in §7.5.1–7.5.2 of the same book: lines and restrictions (pp. 245–246),
Algorithm 7.43 and the proof of Claim 7.44 (p. 246), and the Boolean hypercube with Lemma 7.47
(pp. 248–249). Problem 7.6(2), p. 273, bounds the communication of the scheme built from a
$q$-query smooth code by $q(\log\hat n+\log|\Sigma|)$ bits; here $q=d+1$, $\hat n=|F|^m$ and
$\Sigma=F$. The exact field-size condition and the individual-server view are derived here. No
collusion guarantee is asserted. -/

public section

namespace Cslib.CodingTheory.LineRetrieval

open Finset Polynomial Cslib.Crypto.PrivateInformationRetrieval
open MetaMathlibExt.Complexity.KeyTheorems.Algebrization
open scoped ENNReal
variable {F : Type*} [Field F] {m n d : ℕ}

/-- **Embed an address in the field cube.**
Each false coordinate becomes zero and each true coordinate becomes one. At these points
the server polynomial must return the original bit as a field element.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.2, p. 248, which takes the Boolean hypercube as the evaluation points. -/
@[expose] def address (x : Fin m → Bool) : Fin m → F := fun i ↦ if x i then 1 else 0

/-- **The extension returns the database bit at a Boolean address.**
For any Boolean table, evaluating its multilinear extension at the embedded word $x$
returns one or zero according to that entry. This holds also for the zero-dimensional cube.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.2, Lemma 7.47, p. 249. -/
theorem at_address (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) :
    multilinearExt f (address (F := F) x) = if f x then 1 else 0 := by
  have factor (b : Fin m → Bool) (i : Fin m) :
      (if b i then address (F := F) x i else 1 - address x i) = if b i = x i then 1 else 0 := by
    cases h : b i <;> cases j : x i <;> simp [address, j]
  unfold multilinearExt; simp_rw [factor]; rw [sum_eq_single x]
  · simp
  · intro b _ h; obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
  · simp

/-- **The field query at one line parameter.**
For a center $x$, direction $y$ and public parameter $t$, send the vector $x+ty$.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, the line $\ell_{x,y}$, p. 245. -/
@[expose] def point (x y : Fin m → F) (t : F) : Fin m → F := fun i ↦ x i + t * y i

/-- **Polynomial seen along a query line.**
Substitute the affine coordinate polynomials into the Boolean-cube extension of $f$. Each
summand has one affine factor per coordinate.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, restriction of a polynomial to a line, p. 246. -/
@[expose] noncomputable def restriction (f : (Fin m → Bool) → Bool) (x y : Fin m → F) : F[X] :=
  ∑ b : Fin m → Bool, C (if f b then 1 else 0) * ∏ i : Fin m,
    let v := C (x i) + C (y i) * X
    if b i then v else 1 - v

/-- **Degree and values of the line restriction.**
At every field parameter, evaluation of the restricted polynomial gives the actual server
answer for that point. The degree bound holds even when coordinates or the direction vanish.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, restriction of a polynomial to a line, p. 246. -/
theorem restriction_spec (f : (Fin m → Bool) → Bool) (x y : Fin m → F) :
    (restriction f x y).natDegree ≤ m ∧
    ∀ t, (restriction f x y).eval t = multilinearExt f (point x y t) := by
  constructor
  · apply natDegree_sum_le_of_forall_le; intro b _
    apply (natDegree_C_mul_le ..).trans; apply (natDegree_prod_le ..).trans
    calc _ ≤ ∑ _ : Fin m, 1 := by
           apply sum_le_sum; intro i _
           have h : (C (x i) + C (y i) * X).natDegree ≤ 1 :=
             natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans (by simp))
           split_ifs <;> first | exact h | exact (natDegree_sub_le ..).trans (max_le (by simp) h)
         _ = _ := by simp
  · intro t; simp only [restriction, eval_finsetSum, eval_mul, eval_C, eval_prod, multilinearExt]
    apply sum_congr rfl; intro b _; congr 1; apply prod_congr rfl; intro i _
    split_ifs <;> simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, point]
      <;> ring

/-- **Reconstruct a field value by interpolation at zero.**
Server $j$ returns the value at $t_j$. Interpolate all $d+1$ answers, then evaluate the
interpolant at zero. This formula uses no side information about the direction or database.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, Algorithm 7.43, p. 246. -/
@[expose] noncomputable def recover (t : Fin (d + 1) → F) (a : Fin (d + 1) → F) :=
  (Lagrange.interpolate univ t a).eval 0

/-- **Exact decoding from distinct server parameters.**
If $m\le d$ and the $d+1$ parameters are distinct, the reconstructed field element is the
requested database bit for every direction. Nonzero parameters are needed later for privacy,
not for this correctness statement.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, Algorithm 7.43 and the proof of Claim 7.44, p. 246. -/
theorem decode (f : (Fin m → Bool) → Bool) (x : Fin m → Bool) (y : Fin m → F)
    (t : Fin (d + 1) ↪ F) (hd : m ≤ d) :
    recover t (fun j ↦ multilinearExt f (point (address x) y (t j))) = if f x then 1 else 0 := by
  let p := restriction f (address x) y
  obtain ⟨hp, he⟩ := restriction_spec f (address x) y
  have H : p = Lagrange.interpolate univ t (fun j ↦ multilinearExt f (point (address x) y (t j))) :=
    Lagrange.eq_interpolate_of_eval_eq _ t.injective.injOn
      (degree_le_natDegree.trans_lt (by
        simp only [card_univ, Fintype.card_fin]; exact_mod_cast hp.trans_lt (Nat.lt_succ_of_le hd)))
      (fun j _ ↦ he (t j))
  rw [recover, ← H, he, show point (address x) y 0 = address x by funext i; simp [point]]
  exact at_address _ _

private noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : PMF A :=
  PMF.ofFintype (fun _ ↦ (Fintype.card A : ℝ≥0∞)⁻¹) (by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (by simp))

private lemma uniform_map {A : Type*} [Fintype A] [Nonempty A] (e : A ≃ A) :
    (uniform A).map e = uniform A := by
  classical
  ext a; rw [PMF.map_apply]; simp only [uniform, PMF.ofFintype_apply]
  rw [e.tsum_eq (fun b ↦ if a = b then (Fintype.card A : ℝ≥0∞)⁻¹ else 0)]; simp

private noncomputable def lineEquiv (x : Fin m → F) (t : F) (ht : t ≠ 0) :
    (Fin m → F) ≃ (Fin m → F) where
  toFun y := point x y t
  invFun q := fun i ↦ (q i - x i) / t
  left_inv y := by funext i; dsimp [point]; field_simp; ring
  right_inv q := by funext i; dsimp [point]; field_simp; ring

/-- **One round of private retrieval from replicated Boolean tables.**
An injection names the $n$ entries by $m$-bit addresses (unused addresses get false). The
coin is one uniform direction in $F^m$. Server $j$ receives only its evaluation point and
returns one field element computed from its replica. The client tests whether the result
at zero equals one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
the line protocol is Algorithm 7.43, §7.5.1, p. 246, of the same book. -/
noncomputable def scheme [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F) :
    UniformScheme n Bool (Fin (d + 1)) (Fin m → F) F (Fin m → F) Unit := by
  classical
  exact {
    coins := uniform _
    query := fun i y ↦ (fun j ↦ point (address (name i)) y (t j), ())
    answer := fun _ db q ↦ multilinearExt (Function.extend name db (fun _ ↦ false)) q
    reconstruct := fun _ a ↦ decide (recover t a = 1) }

/-- **Honest reconstruction works for every value of the coin.**
If $d\ge m$, every database, index, and direction produces its requested bit. No exceptional
coin is discarded, even when every honest reply is made at the requested address itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
the decoding step is Algorithm 7.43, §7.5.1, p. 246, of the same book. -/
theorem correct [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F) (hd : m ≤ d) :
    (scheme name t).PerfectlyCorrect := by
  classical
  intro db i y; dsimp only [scheme]
  rw [decode _ _ _ _ hd, name.injective.extend_apply]; cases db i <;> simp

/-- **Each server receives an exactly uniform field vector.**
For a fixed nonzero server parameter and any requested entry, every query vector has
probability $1/|F|^m$. The affine change of variables is bijective on all directions,
including zero; distinctness of parameters plays no role in this marginal calculation.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§7.5.1, proof of Claim 7.44, p. 246. -/
theorem query_mass [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F)
    (i : Fin n) (j : Fin (d + 1)) (hj : t j ≠ 0) (q : Fin m → F) :
    (scheme name t).queryLaw j i q = ((Fintype.card F : ℝ≥0∞) ^ m)⁻¹ := by
  change ((uniform _).map (lineEquiv (address (name i)) (t j) hj)) q = _
  rw [uniform_map]; simp [uniform]

/-- **Perfect single-server privacy.**
Nonzero parameters ensure that the query law is the same at all requested indices. The
responses, being deterministic given the replicated database and query, need no extra coins.
This statement is marginal: it does not assert that queries of different servers are independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
the exercise uses noncommunicating servers, with the PIR definition on p. 272. Uniformity of each
query is in the proof of Claim 7.44, §7.5.1, p. 246, of the same book. -/
theorem private_query [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F)
    (ht : ∀ j, t j ≠ 0) : (scheme name t).PerfectlyPrivate := by
  intro j i k; ext q; rw [query_mass _ _ _ _ (ht j), query_mass _ _ _ _ (ht j)]

/-- **The individual query-and-reply view is independent of the address.**
Fix a database and a server with nonzero parameter. Attaching the deterministic field reply
to the visible query preserves equality of laws at any two requested entries. This excludes
the private client coin and the other servers' messages from the view.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273,
with the PIR definition on p. 272; this explicit consequence for an honest server's view is proved
here. -/
theorem view [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F)
    (j : Fin (d + 1)) (hj : t j ≠ 0) (db : Fin n → Bool) (i k : Fin n) :
    let p := scheme name t
    let visible := fun h r ↦ ((p.query h r).1 j, p.answer j db ((p.query h r).1 j))
    p.coins.map (visible i) = p.coins.map (visible k) := by
  intro p visible
  have h : p.queryLaw j i = p.queryLaw j k := by
    ext q; rw [query_mass _ _ _ _ hj, query_mass _ _ _ _ hj]
  simpa only [UniformScheme.queryLaw, PMF.map_comp, Function.comp_def, visible] using
    congrArg (PMF.map fun q ↦ (q, p.answer j db q)) h

/-- **Enough field elements for distinct private server parameters.**
A finite field of size $q$ has room for $d+1$ distinct nonzero parameters exactly when
$d+2\le q$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
the exact field-size equivalence is derived here. -/
theorem nodes_iff (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    (∃ t : Fin (d + 1) ↪ F, ∀ j, t j ≠ 0) ↔ d + 2 ≤ Fintype.card F := by
  classical
  have hpos := Fintype.card_pos (α := F)
  constructor
  · rintro ⟨t, h⟩
    let e : Fin (d + 1) ↪ Fˣ := ⟨fun j ↦ Units.mk0 (t j) (h j),
      fun _ _ he ↦ t.injective (congrArg Units.val he)⟩
    have hcard := Fintype.card_le_of_injective _ e.injective
    rw [Fintype.card_fin, Fintype.card_units] at hcard; omega
  · intro h; obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (d + 1)) (β := Fˣ)
      (by rw [Fintype.card_fin, Fintype.card_units]; omega)
    exact ⟨e.trans ⟨Units.val, Units.val_injective⟩, fun j ↦ (e j).ne_zero⟩

/-- **Query, reply and bit counts on a fixed field.**
There are $d+1$ servers: each receives $m$ field elements and sends back one. With fixed
binary encodings of the query vector and the reply, the bit cost is
$(d+1)(\lceil\log_2(q^m)\rceil+\lceil\log_2 q\rceil)$ for $q=|F|$. Server labels and
parameters are fixed by the protocol; the locally retained direction is not transmitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(2)–(3), p. 273;
these finite counts specialize the communication requested there to field-vector queries. -/
theorem communication [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F) :
    (scheme name t).communication = (d + 1) *
      (Nat.clog 2 (Fintype.card F ^ m) + Nat.clog 2 (Fintype.card F)) := by
  simp [UniformScheme.communication, uniformCommunication]

/-- **Exact costs and direction bits on a binary extension field.**
If $|F|=2^s$, sending and receiving one field element costs exactly $s$ bits. The total is
$(d+1)(m+1)s$ bits; the client can generate the uniform direction with precisely $ms$ fair
bits, since the two finite spaces are in bijection. These are distinct budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(2)–(3), p. 273.
Problem 7.6(2) gives the count $q(\log\hat n+\log|\Sigma|)$ with $q=d+1$, $\hat n=|F|^m$ and
$\Sigma=F$, which is $(d+1)(m+1)s$ when $|F|=2^s$. The bijection for the direction bits is
derived here. -/
theorem dyadic_cost [Fintype F] (name : Fin n ↪ (Fin m → Bool)) (t : Fin (d + 1) ↪ F)
    (s : ℕ) (hq : Fintype.card F = 2 ^ s) :
    (scheme name t).communication = (d + 1) * (m + 1) * s ∧
    Nonempty ((Fin (m * s) → Bool) ≃ (Fin m → F)) := by
  constructor
  · rw [communication name t, hq, ← pow_mul, Nat.clog_pow _ _ (by decide),
      Nat.clog_pow _ _ (by decide)]; ring
  · exact ⟨Fintype.equivOfCardEq (by simp [hq, ← pow_mul, Nat.mul_comm])⟩

/-- **A family with polylogarithmic communication and server count.**
For an $n$-bit database let $m=\lceil\log_2 n\rceil$ and $s=\lceil\log_2(m+2)\rceil$. The
field of size $2^s$ supplies $m+1$ distinct nonzero nodes. This yields perfect correctness
and single-server privacy with exactly $(m+1)^2s$ communicated bits, at most $(m+1)^3$.
No efficiency of a party's local evaluation or resistance to collusion is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
it asks for polylogarithmic server and communication bounds. Problem 7.6(2), p. 273, gives the
count $q(\log\hat n+\log|\Sigma|)$, which with $q=m+1$, $\hat n=|F|^m$ and $\Sigma=F$ is
$(m+1)^2s$. The choice of dimensions is derived here. -/
theorem family (n : ℕ) : let m := Nat.clog 2 n
    let s := Nat.clog 2 (m + 2)
    let F := GaloisField 2 s
    letI := Fintype.ofFinite F
    ∃ (name : Fin n ↪ (Fin m → Bool)) (t : Fin (m + 1) ↪ F), (∀ j, t j ≠ 0) ∧
      (scheme name t).PerfectlyCorrect ∧ (scheme name t).PerfectlyPrivate ∧
      (scheme name t).communication = (m + 1) ^ 2 * s ∧
      (scheme name t).communication ≤ (m + 1) ^ 3 := by
  classical
  intro m s F; let := Fintype.ofFinite F
  have hs : 0 < s := Nat.clog_pos (by decide) (by omega)
  have hq : Fintype.card F = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s hs.ne'
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin m → Bool)
    (by simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
        exact Nat.le_pow_clog (by decide) n)
  obtain ⟨t, ht⟩ := (nodes_iff F m).mpr (hq ▸ Nat.le_pow_clog (by decide) (m + 2))
  have hcost := (dyadic_cost name t s hq).1
  rw [← sq] at hcost
  refine ⟨name, t, ht, correct _ _ le_rfl, private_query _ _ ht, hcost, ?_⟩
  rw [hcost, pow_succ (m + 1) 2]; apply Nat.mul_le_mul_left
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self (n := m + 1))

/-- **Full Boolean databases without any padding.**
For $n=2^m$ every cube word can be used, in any desired address order. There is a choice of
$m+1$ nonzero server parameters that works simultaneously for **all** such orderings and
all replicated tables. At extension degree $s=\lceil\log_2(m+2)\rceil$ the exact transcript
cost is $(m+1)^2s$ bits and the direction can be sampled from $ms$ fair bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.6(3), p. 273;
Problem 7.6(2), p. 273, gives the count $q(\log\hat n+\log|\Sigma|)$, which here is $(m+1)^2s$.
The full-cube specialization is derived here. -/
theorem full_cube (m : ℕ) : let s := Nat.clog 2 (m + 2)
    let F := GaloisField 2 s
    letI := Fintype.ofFinite F
    ∃ t : Fin (m + 1) ↪ F, (∀ j, t j ≠ 0) ∧ ∀ order : Fin (2 ^ m) ≃ (Fin m → Bool),
      let p := scheme order.toEmbedding t
      p.PerfectlyCorrect ∧ p.PerfectlyPrivate ∧ p.communication = (m + 1) ^ 2 * s ∧
      Nonempty ((Fin (m * s) → Bool) ≃ (Fin m → F)) := by
  classical
  intro s F; let := Fintype.ofFinite F
  have hs : 0 < s := Nat.clog_pos (by decide) (by omega)
  have hq : Fintype.card F = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s hs.ne'
  obtain ⟨t, ht⟩ := (nodes_iff F m).mpr (hq ▸ Nat.le_pow_clog (by decide) (m + 2))
  refine ⟨t, ht, fun order ↦ ⟨correct _ _ le_rfl, private_query _ _ ht, ?_⟩⟩
  simpa only [sq] using dyadic_cost order.toEmbedding t s hq

end Cslib.CodingTheory.LineRetrieval
