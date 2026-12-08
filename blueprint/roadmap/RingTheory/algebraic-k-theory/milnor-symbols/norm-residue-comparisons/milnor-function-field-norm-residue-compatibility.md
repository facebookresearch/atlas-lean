# Milnor norms commute with geometric valuation residues

Let $L/K$ be a finite extension of one-variable function fields and let $v$ be
a geometric discrete valuation of $K$. For each prolongation $w$ of $v$ to $L$,
write $\kappa(v)$ and $\kappa(w)$ for the residue fields, and write $\partial_v$
and $\partial_w$ for the Milnor tame residues. For $x\in K_i^M(L)$,

$$
\partial_v\bigl(N_{L/K}(x)\bigr)
=\sum_{w\mid v}N_{\kappa(w)/\kappa(v)}\bigl(\partial_w(x)\bigr)
\quad\text{in }K_{i-1}^M(\kappa(v)).
$$

## Proof sketch

Apply the valuation/corestriction rule for the integral Milnor cycle module.
The corestriction in this rule is the Milnor norm; the norm's tower independence
identifies the map for a finite extension with the composite of simple norms
for any tower. Each term uses the residue at the prolongation followed by the
corestriction of its residue-field extension. There is no extra ramification factor in this norm–residue formula.

## Depends on

- [Transfers in Milnor K-theory](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-transfer.md)
- [Discrete-valuation residues in Milnor K-theory](milnor-k-discrete-valuation-residue.md)

## Proof depends on

- [Kato independence of Milnor norm towers](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-transfer-tower-independence.md)

## Sources

- M. Rost, *Chow groups with coefficients*, Documenta Mathematica 1 (1996), 319–393 — [published edition](https://ems.press/content/serial-article-files/25789), §1, rule (R3b) and Theorem 1.4 (Milnor K-theory as a cycle module).
- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter III, Corollary 7.6.3 and Proposition 7.6.4 (Milnor norm construction); Exercise 7.9 gives a special constant-field case.
