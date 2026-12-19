# First resolvent identity with a left operator factor

**Lemma (Teschl, §2.4, (2.84), p. 85, and §6.1, proof of Lemma 6.2, p. 158).** Let $A$ be a closed linear operator and $B$ a linear operator on a separable complex Hilbert space $H$, with respective domains $D(A)$ and $D(B)$ satisfying $D(A)\subseteq D(B)$. Write $I$ for the identity on $H$. The resolvent set $\rho(A)$ consists of the $v\in\mathbb{C}$ for which $A-vI:D(A)\to H$ is bijective with bounded inverse $R_A(v)=(A-vI)^{-1}$, regarded as an operator $H\to H$ with range $D(A)$. For $z,w\in\rho(A)$, the everywhere-defined products satisfy

$$
BR_A(z)-BR_A(w)=(z-w)(BR_A(w))R_A(z).
$$

In particular, if $BR_A(w)$ is bounded for one $w\in\rho(A)$, then $BR_A(z)$ is bounded for every $z\in\rho(A)$.

## Depends on

- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): the composition of $BR_A(w)$ and $R_A(z)$ is bounded when both factors are bounded.

## Proof

For $x\in H$, set $u=R_A(z)x\in D(A)$. Then

$$
(A-wI)u=(A-zI)u+(z-w)u=x+(z-w)R_A(z)x.
$$

Applying $R_A(w)$ and subtracting $R_A(w)x$ gives

$$
R_A(z)x-R_A(w)x=(z-w)R_A(w)R_A(z)x.
$$

Both resolvent values on the left lie in $D(A)$, as does the product on the right because its outer factor is $R_A(w)$. Since $D(A)\subseteq D(B)$, applying $B$ and using linearity gives the claimed identity. If $BR_A(w)$ is bounded, then so is its composition with the bounded operator $R_A(z)$. The identity expresses $BR_A(z)$ as a sum of bounded operators.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.4, (2.69)–(2.71), p. 83, and the first resolvent identity and its proof, (2.84)–(2.85), p. 85; [§6.1, proof of Lemma 6.2, p. 158](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), final step transferring boundedness between resolvent parameters.
