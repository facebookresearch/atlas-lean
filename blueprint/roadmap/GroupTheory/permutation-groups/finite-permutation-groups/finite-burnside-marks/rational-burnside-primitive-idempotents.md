# Rational primitive idempotents of a Burnside ring

For a finite group $G$, the rational mark isomorphism
$\mathbb Q\otimes A(G)\simeq\prod_{[H]}\mathbb Q$ sends the primitive
idempotent $e_H^G$ to the indicator of the subgroup conjugacy class $[H]$.
These are all the nonzero primitive idempotents. They satisfy
the Gluck–Yoshida formula

$$
e_H^G=\frac{1}{|N_G(H)|}\sum_{J\leq H}|J|\,\mu(J,H)[G/J],
$$

where the sum runs over actual subgroups of $H$. Here $\mu$ is the
Möbius function of the subgroup lattice.

## Proof sketch

The rationalization of the mark map is an isomorphism by the finite index
formula. Primitive idempotents of the product are its individual coordinate
indicators. To compute the mark of the displayed sum at $K$, use
$|J|\,|(G/J)^K|=|\{g\in G:g^{-1}Kg\leq J\}|$. Interchange the two finite
sums. Each $g$ with $g^{-1}Kg\leq H$ contributes the sum of $\mu(J,H)$ over
$g^{-1}Kg\leq J\leq H$, which equals $1$ if $g^{-1}Kg=H$ and $0$ otherwise
by the inverse-zeta identity. When $K$ is conjugate to $H$, the set of such
$g$ has cardinality $|N_G(H)|$, and otherwise it is empty. This proves the
claimed characteristic marks and hence the formula.

## Depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Möbius inversion of Burnside orbit coefficients](burnside-orbit-coefficients-by-mobius-inversion.md)

## Proof depends on

- [The mark lattice and its index](finite-group-mark-lattice-index.md)

## Sources

- Serge Bouc, *Burnside rings*, in *Handbook of Algebra*, vol. 2 (2000) — [author copy](https://www.lamfa.u-picardie.fr/bouc/burnamscorr.pdf), §3.3, rational mark coordinates and Theorem 3.3.5, author pp. 8–10.
