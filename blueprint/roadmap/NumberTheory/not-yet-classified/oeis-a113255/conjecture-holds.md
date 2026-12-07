# Conjecture holds

Claimed to hold (unrefereed): The OEIS definition (offset 0; -1, 4, 227, 5329; a(n) = -4a(n-1) + 324a(n-3) +
6561a(n-4)) matches the Lean a. formal-conjectures tags the conjecture research solved, with a
public sorry-free formal proof of exactly 'forall n, IsSquare (a (2n+1))'. Independent check:
a(2m+1) = b_m^2 with b_0 = 2, b_1 = 73, b_{m+2} = -4 b_{m+1} - 81 b_m. Both sides satisfy the
order-3 recurrence with characteristic roots {81, beta^2, conj(beta)^2}, where beta = -2 + i
sqrt 77 and |beta|^2 = 81; the identity was checked for m < 199. OEIS still says 'Conjecture'.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: OEIS A113255 (C. Dement, 2005), https://oeis.org/A113255; public Lean proof,
theorem oeis_a113255_conjecture_solved,
https://github.com/KitaKen1/oeis-a113249-family-square-terms-lean/blob/9b999db08344184285e8050c2722c845fd5f5309/lean/OeisA113249FamilyFC.lean#L126-L134;
formal-conjectures OEIS/113255.lean,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/113255.lean.
Moved from `OpenConjectures/NumberTheory/OeisA113255`.
