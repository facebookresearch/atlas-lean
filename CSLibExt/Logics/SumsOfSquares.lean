/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.Basic.Real.Basic

/-!
# Sums-of-Squares proof system

These predicates check proposed identities in the real polynomial ring on $n$ variables.
Inequality premises and both signs of the Boolean axioms take sum-of-squares multipliers in
an inequality derivation. In the mixed form, the Boolean axioms instead join the equations,
which take arbitrary polynomial multipliers. The equational refutation is the mixed form
with no inequalities and target $-1$. In `MixedDerivation`, an equation multiplier need not
obey the bound for a difference of two sum-of-squares multipliers in
`totalDegree_split_multiplier_le`. The degree bound and monomial count are applied before
cancellation between separate summands.

## References

* Noah Fleming, Pravesh Kothari, and Toniann Pitassi, *Semialgebraic Proofs and Efficient
  Algorithm Design*, Foundations and Trends in Theoretical Computer Science 14(1–2) (2019),
  1–221. Definitions 3.54–3.55 and the complexity measures following them in ECCC TR19-106,
  revision 3 (2020). https://doi.org/10.1561/0400000086
* Christoph Berkholz, *The Relation between Polynomial Calculus, Sherali-Adams, and
  Sum-of-Squares Proofs*, STACS 2018, LIPIcs 96, 11:1–11:14, §2.2, identity (3).
  https://doi.org/10.4230/LIPIcs.STACS.2018.11
-/

@[expose] public section

open MonomialOrder MvPolynomial
open scoped BigOperators

namespace Cslib.Logic.SoS

local notation "P[" n "]" => MvPolynomial (Fin n) ℝ
local notation "B[" j "]" => X j ^ 2 - X j

variable {n k m : ℕ}

/-- **Certificate degree.** For a free summand $s$ and a finite family $t_i$ of already formed
product summands, take the maximum of their total degrees in $\mathbb R[x_1,\ldots,x_n]$.
The zero polynomial and the maximum over an empty family contribute $0$. See Fleming, Kothari,
and Pitassi, ECCC TR19-106 rev. 3, after Definition 3.55, and Berkholz, §2.2 after (3). -/
noncomputable def degree {ι : Type*} [Fintype ι] (s : P[n]) (t : ι → P[n]) : ℕ :=
  max s.totalDegree (Finset.univ.sup fun i => (t i).totalDegree)

/-- **Certificate monomial size.** For a free summand $s$ and a finite family of product
summands $t_i$ over the reals, count the nonzero monomials of $s$ and of each $t_i$ separately.
A monomial occurring in more than one summand is counted once per summand, even if it cancels
when the summands are added. A zero summand contributes nothing. This is the monomial count
of Fleming, Kothari, and Pitassi, ECCC TR19-106 rev. 3, after Definition 3.55, not a bit-size
measure or a count of the monomials of the square roots. -/
noncomputable def monomialSize {ι : Type*} [Fintype ι] (s : P[n]) (t : ι → P[n]) : ℕ :=
  s.support.card + ∑ i, (t i).support.card

/-- **Termwise degree bound.** The certificate degree is at most $d$ exactly when the free
summand and each product summand have total degree at most $d$. -/
theorem degree_le_iff {ι : Type*} [Fintype ι] {s : P[n]} {t : ι → P[n]} {d : ℕ} :
    degree s t ≤ d ↔ s.totalDegree ≤ d ∧ ∀ i, (t i).totalDegree ≤ d := by
  simp only [degree, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- **Degree of a product summand.** The total degree of any individual product summand is
at most the certificate degree. -/
theorem totalDegree_le_degree {ι : Type*} [Fintype ι] (s : P[n]) (t : ι → P[n]) (i : ι) :
    (t i).totalDegree ≤ degree s t :=
  (degree_le_iff.mp le_rfl).2 i

/-- **Monomial size with one more product.** For a family indexed by $\mathrm{Fin}(k+1)$,
separate the support count of the product indexed by $0$ from the count for the remaining
products, retaining the free summand in the latter count. -/
theorem monomialSize_succ (s : P[n]) (t : Fin (k + 1) → P[n]) :
    monomialSize s t = (t 0).support.card + monomialSize s (fun i : Fin k => t i.succ) := by
  rw [monomialSize, Fin.sum_univ_succ, monomialSize, add_left_comm]

/-- **Monomial size with no products.** With only the free summand, the monomial size is
its support cardinality. -/
@[simp] theorem monomialSize_empty (s : P[n]) (t : Fin 0 → P[n]) :
    monomialSize s t = s.support.card := by
  simp [monomialSize]

/-- **Inequality derivation.** A degree-$d$ certificate of $p \ge c$ from the real polynomial
inequalities $P$ consists of a free sum of squares $s$, a finite list (indexed by $\mathrm{Fin}(k)$)
of premise polynomials $a_i$ and sum-of-squares multipliers $q_i$, and the identity
$s+\sum_i a_i q_i=p-c$. Each $a_i$ must belong to $P$ or be $X_j^2-X_j$ or $X_j-X_j^2$ for some
$j$. The free summand and every individual product have total degree at most $d$; zero products
are allowed and contribute degree $0$ to the natural-valued measure. In the multiplier-bound
formulation, use the extended-degree convention $\deg 0=-\infty$, with $d-\deg 0=+\infty$.
Then $\deg q_i\le d-\deg a_i$ is automatic when either factor is zero. For nonzero factors,
$\deg(a_iq_i)=\deg a_i+\deg q_i$, so the two bounds agree. Zero products can also be dropped
without changing the identity. See Fleming, Kothari, and Pitassi, ECCC TR19-106 rev. 3,
Definition 3.54. -/
def InequalityDerivation (P : Finset P[n]) (d : ℕ) (p : P[n]) (c : ℝ)
    (s : P[n]) (a q : Fin k → P[n]) : Prop :=
  IsSumSq s ∧ (∀ i, (a i ∈ P ∨ ∃ j, a i = B[j] ∨ a i = -B[j]) ∧ IsSumSq (q i)) ∧
    degree s (fun i => a i * q i) ≤ d ∧ s + ∑ i, a i * q i = p - C c

/-- **Inequality certificate test.** The degree bound can be checked on the free sum of squares
and on each product separately. The two permissible directions of each Boolean axiom are
$X_j^2-X_j$ and $X_j-X_j^2$. -/
theorem inequalityDerivation_iff {P : Finset P[n]} {d : ℕ} {p s : P[n]} {c : ℝ}
    {a q : Fin k → P[n]} :
    InequalityDerivation P d p c s a q ↔
      (IsSumSq s ∧ s.totalDegree ≤ d) ∧
      (∀ i, (a i ∈ P ∨ ∃ j, a i = B[j] ∨ a i = X j - X j ^ 2) ∧
        IsSumSq (q i) ∧ (a i * q i).totalDegree ≤ d) ∧
      s + ∑ i, a i * q i = p - C c := by
  simp only [InequalityDerivation, degree_le_iff, neg_sub]
  constructor
  · rintro ⟨hs, h, ⟨hd, hprod⟩, heq⟩
    exact ⟨⟨hs, hd⟩, fun i => ⟨(h i).1, (h i).2, hprod i⟩, heq⟩
  · rintro ⟨⟨hs, hd⟩, h, heq⟩
    exact ⟨hs, fun i => ⟨(h i).1, (h i).2.1⟩, ⟨hd, fun i => (h i).2.2⟩, heq⟩

/-- **Inequality refutation.** A degree-$d$ inequality certificate with these witnesses is a
refutation when its target is $-1 \ge 0$. See Fleming, Kothari, and Pitassi, ECCC TR19-106
rev. 3, Definition 3.55. -/
def InequalityRefutation (P : Finset P[n]) (d : ℕ) (s : P[n]) (a q : Fin k → P[n]) : Prop :=
  InequalityDerivation P d (-1) 0 s a q

/-- **Inequality refutation identity.** One can check a refutation by testing that its
summands add to $-1$, with the same sum-of-squares, premise and degree checks as for an
inequality derivation. -/
theorem inequalityRefutation_iff {P : Finset P[n]} {d : ℕ} {s : P[n]} {a q : Fin k → P[n]} :
    InequalityRefutation P d s a q ↔
      (IsSumSq s ∧ s.totalDegree ≤ d) ∧
      (∀ i, (a i ∈ P ∨ ∃ j, a i = B[j] ∨ a i = X j - X j ^ 2) ∧
        IsSumSq (q i) ∧ (a i * q i).totalDegree ≤ d) ∧
      s + ∑ i, a i * q i = -1 := by
  unfold InequalityRefutation
  rw [inequalityDerivation_iff, map_zero, sub_zero]

/-- **Degree of an inequality refutation.** In a refutation the products alone determine the
certificate degree: the free sum of squares has degree at most the maximum product degree.
The maximum over no products is taken to be $0$. -/
theorem degree_of_inequalityRefutation {P : Finset P[n]} {d : ℕ} {s : P[n]} {a q : Fin k → P[n]}
    (h : InequalityRefutation P d s a q) :
    degree s (fun i => a i * q i) = Finset.univ.sup (fun i => (a i * q i).totalDegree) := by
  have heq := (inequalityRefutation_iff.mp h).2.2
  have hs : s = -1 - ∑ i, a i * q i := eq_sub_of_add_eq heq
  unfold degree
  apply max_eq_right
  calc
    s.totalDegree ≤ max (-1 : P[n]).totalDegree (∑ i, a i * q i).totalDegree :=
      hs.symm ▸ totalDegree_sub _ _
    _ = (∑ i, a i * q i).totalDegree := by
      rw [totalDegree_neg, totalDegree_one, zero_max]
    _ ≤ _ := totalDegree_finsetSum _ _

/-- **Mixed derivation.** With inequalities $P$ and equations $f_i=0$, this checks a
certificate of $p\ge c$ of the form
$s+\sum_i a_i q_i+\sum_i g_i f_i+\sum_j h_j(X_j^2-X_j)=p-c$ in the real polynomial ring
on $n$ variables. The $a_i$ are drawn from $P$; $s$ and every $q_i$ are sums of squares.
The equation multipliers $g_i$ and Boolean equation multipliers $h_j$ are arbitrary. Each
of the three families of products is checked termwise against the degree bound $d$, as is $s$;
zero summands have degree $0$. A mixed refutation uses $p=-1$ and $c=0$. See Berkholz,
§2.2, identity (3), with $p-c$ as the target. -/
def MixedDerivation (P : Finset P[n]) (f : Fin m → P[n]) (d : ℕ) (p : P[n]) (c : ℝ)
    (s : P[n]) (a q : Fin k → P[n]) (g : Fin m → P[n]) (h : Fin n → P[n]) : Prop :=
  IsSumSq s ∧
    (∀ i, a i ∈ P ∧ IsSumSq (q i)) ∧
    degree s (Sum.elim (fun i => a i * q i)
      (Sum.elim (fun i => g i * f i) (fun j => h j * B[j]))) ≤ d ∧
    s + (∑ i, a i * q i) + (∑ i, g i * f i) + ∑ j, h j * B[j] = p - C c

/-- **Mixed certificate test.** Check the bound on $s$ and on the products for the inequality,
equation and Boolean equation families separately. Only the inequality multipliers must be
sums of squares. -/
theorem mixedDerivation_iff {P : Finset P[n]} {f : Fin m → P[n]} {d : ℕ} {p s : P[n]} {c : ℝ}
    {a q : Fin k → P[n]} {g : Fin m → P[n]} {h : Fin n → P[n]} :
    MixedDerivation P f d p c s a q g h ↔
      (IsSumSq s ∧ s.totalDegree ≤ d) ∧
      (∀ i, a i ∈ P ∧ IsSumSq (q i) ∧ (a i * q i).totalDegree ≤ d) ∧
      (∀ i, (g i * f i).totalDegree ≤ d) ∧
      (∀ j, (h j * B[j]).totalDegree ≤ d) ∧
      s + (∑ i, a i * q i) + (∑ i, g i * f i) + ∑ j, h j * B[j] = p - C c := by
  simp only [MixedDerivation, degree_le_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨hs, ha, ⟨hd, hi, hg, hh⟩, heq⟩
    exact ⟨⟨hs, hd⟩, fun i => ⟨(ha i).1, (ha i).2, hi i⟩, hg, hh, heq⟩
  · rintro ⟨⟨hs, hd⟩, ha, hg, hh, heq⟩
    exact ⟨hs, fun i => ⟨(ha i).1, (ha i).2.1⟩, ⟨hd, fun i => (ha i).2.2, hg, hh⟩, heq⟩

/-- **Equational refutation.** For real equations $f_i=0$ on Boolean variables, a degree-$d$
refutation is a mixed certificate with no inequalities and target $-1\ge 0$. Equivalently,
$\sum_i g_i f_i+\sum_j h_j(X_j^2-X_j)=-1-s$, where $s$ is a sum of squares and $g_i,h_j$ are
arbitrary polynomials. The total degree of $s$ and of each individual product is at most $d$.
See Berkholz, §2.2, identity (3), with no inequalities and $-1$ on its right. -/
def EquationRefutation (f : Fin m → P[n]) (d : ℕ) (s : P[n])
    (g : Fin m → P[n]) (h : Fin n → P[n]) : Prop :=
  MixedDerivation ∅ f d (-1) 0 s (Fin.elim0 : Fin 0 → P[n]) Fin.elim0 g h

/-- **Equational refutation identity.** In the purely equational form, the two families of
products must add to $-1-s$, with the degree bound checked on $s$ and each product. -/
theorem equationRefutation_iff {f : Fin m → P[n]} {d : ℕ} {s : P[n]}
    {g : Fin m → P[n]} {h : Fin n → P[n]} :
    EquationRefutation f d s g h ↔
      (IsSumSq s ∧ s.totalDegree ≤ d) ∧
      (∀ i, (g i * f i).totalDegree ≤ d) ∧ (∀ j, (h j * B[j]).totalDegree ≤ d) ∧
      (∑ i, g i * f i) + ∑ j, h j * B[j] = -1 - s := by
  simp only [EquationRefutation, mixedDerivation_iff, Fin.forall_fin_zero, true_and,
    Fin.sum_univ_zero, add_zero, map_zero, sub_zero, eq_sub_iff_add_eq]
  simp only [add_left_comm, add_comm]

-- In degree-lex order the leading coefficients of squares are nonnegative,
-- and adding polynomials with nonnegative leading coefficients cannot cancel a leading term.
private theorem sumSq_leadingCoeff_nonneg_and_even_degree {p : P[n]} (hp : IsSumSq p) :
    0 ≤ degLex.leadingCoeff p ∧ Even p.totalDegree := by
  induction hp with
  | zero => simp
  | @sq_add a s _ ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih
    have hlc : 0 < degLex.leadingCoeff (a * a) :=
      lt_of_le_of_ne (by rw [MonomialOrder.leadingCoeff_mul]; exact mul_self_nonneg _)
        (degLex.leadingCoeff_ne_zero_iff.mpr (mul_ne_zero ha ha)).symm
    have heven : Even (a * a).totalDegree := by
      rw [totalDegree_mul_of_isDomain ha ha]
      exact ⟨a.totalDegree, rfl⟩
    rcases lt_trichotomy (degLex.toSyn (degLex.degree (a * a)))
        (degLex.toSyn (degLex.degree s)) with hlt | heq | hgt
    · rw [add_comm, degLex.leadingCoeff_add_of_lt hlt,
        ← degree_degLexDegree (f := s + a * a), degLex.degree_add_of_lt hlt, degree_degLexDegree]
      exact ih
    · have hm := degLex.toSyn.injective heq
      have hc : (a * a + s).coeff (degLex.degree (a * a)) =
          degLex.leadingCoeff (a * a) + degLex.leadingCoeff s := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact congrArg ((a * a).coeff (degLex.degree (a * a)) + ·) (congrArg s.coeff hm)
      have hd : degLex.degree (a * a + s) = degLex.degree (a * a) := by
        apply degLex.toSyn.injective
        refine le_antisymm ?_ (degLex.le_degree (mem_support_iff.mpr ?_))
        · simpa only [← heq, sup_idem] using
            (degLex.degree_add_le (f := a * a) (g := s))
        · rw [hc]
          exact (add_pos_of_pos_of_nonneg hlc ih.1).ne'
      refine ⟨?_, ?_⟩
      · simpa only [MonomialOrder.leadingCoeff, hd, hc] using add_nonneg hlc.le ih.1
      · rw [← degree_degLexDegree (f := a * a + s), hd, degree_degLexDegree]
        exact heven
    · rw [degLex.leadingCoeff_add_of_lt hgt, ← degree_degLexDegree (f := a * a + s),
        degLex.degree_add_of_lt hgt, degree_degLexDegree]
      exact ⟨hlc.le, heven⟩

/-- **Degree bound for splitting an equation into two inequalities.** If $f\ne 0$ and the two
products $f q_+$ and $(-f)q_-$ have degree at most $d$, with both multipliers sums of squares,
then the combined multiplier $q_+-q_-$ has total degree at most
$2\lfloor(d-\deg f)/2\rfloor$ (natural-number subtraction). -/
theorem totalDegree_split_multiplier_le {f qPos qNeg : P[n]} {d : ℕ} (hf : f ≠ 0)
    (hsPos : IsSumSq qPos) (hsNeg : IsSumSq qNeg)
    (hdPos : (f * qPos).totalDegree ≤ d) (hdNeg : (-f * qNeg).totalDegree ≤ d) :
    (qPos - qNeg).totalDegree ≤ 2 * ((d - f.totalDegree) / 2) := by
  have bound (q : P[n]) (hq : IsSumSq q) (hp : (f * q).totalDegree ≤ d) :
      q.totalDegree ≤ 2 * ((d - f.totalDegree) / 2) := by
    by_cases hz : q = 0
    · simp [hz]
    rw [totalDegree_mul_of_isDomain hf hz] at hp
    obtain ⟨j, hj⟩ := (sumSq_leadingCoeff_nonneg_and_even_degree hq).2
    omega
  refine (totalDegree_sub _ _).trans (max_le (bound qPos hsPos hdPos) (bound qNeg hsNeg ?_))
  simpa only [neg_mul, totalDegree_neg] using hdNeg

end Cslib.Logic.SoS
