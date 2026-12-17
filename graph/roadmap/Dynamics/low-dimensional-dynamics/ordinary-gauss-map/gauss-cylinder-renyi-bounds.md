# Rényi bounds for Gauss cylinders at a fixed depth

Let $G$ be the Gauss map on $I=[0,1]$ with $G(0)=0$, and let $\mu$ be the probability with Lebesgue density $1/((1+x)\log 2)$, using the natural logarithm. There exist constants $c,C>0$ such that for every integer $n\ge1$, every Borel set $A\subseteq I$, and every set $B$ that is a union of irrational cylinders $C_w$ for words $w$ of length $n$ in the positive integers,

$$
c\,\mu(B)\mu(A)\le\mu(B\cap G^{-n}(A))\le C\,\mu(B)\mu(A).
$$

Here $G^{-n}(A)$ is the preimage under the $n$-fold iterate. The union may be empty, finite, or countably infinite, and the constants do not depend on $n$, $B$, or $A$.

## Depends on

- [The inverse Gauss branch for a digit word](gauss-word-inverse.md)

## Proof depends on

- [The absolute Jacobian of a Gauss inverse word](gauss-word-jacobian.md)
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)

## Sources

- Yves Benoist and Frédéric Paulin, Systèmes dynamiques élémentaires, École normale supérieure course notes (2000–2003 courses), Lemma 6.8 and its proof, pp. 50–51; extension to unions in the proofs of Proposition 6.9(ii) and Lemma 6.11, pp. 52–53, https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf (PDF SHA-256 prefix edd667791e6dd12d).
