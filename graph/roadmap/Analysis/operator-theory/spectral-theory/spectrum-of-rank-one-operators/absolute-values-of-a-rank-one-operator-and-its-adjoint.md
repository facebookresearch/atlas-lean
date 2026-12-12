# Absolute values of a rank-one operator and its adjoint

Let $H$ be a complex Hilbert space whose inner product is linear in the second variable, and let $\varphi,\psi\in H$ be nonzero. For $\alpha\in\mathbb C$ set $Tx=\alpha\langle\varphi,x\rangle\psi$. Write $P_v$ for the orthogonal projection onto $\mathbb Cv$, and $|B|=(B^*B)^{1/2}$ for the positive operator square root. Then

$$|T|=sP_\varphi,\qquad |T^*|=sP_\psi,\qquad s=|\alpha|\,\|\varphi\|\,\|\psi\|.$$

Thus taking the adjoint exchanges the two projection lines but does not change the scalar multiplying the projections. If either defining vector is zero, both absolute values are zero.

## Depends on

- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): apply the projection formula to $v/\|v\|$ for $v\ne0$, giving $P_vx=\langle v,x\rangle v/\|v\|^2$.

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md): the adjoint identity gives $T^*x=\overline\alpha\langle\psi,x\rangle\varphi$. Composition now gives $T^*T=s^2P_\varphi$ and $TT^*=s^2P_\psi$.
- [Positive square roots are unique](../../../operator-algebras/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): for either line, $sP_v$ is positive because $\langle x,sP_vx\rangle=s\|P_vx\|^2\ge0$. Its square is $s^2P_v$ by idempotence, so uniqueness of the positive square root identifies the two absolute values.

## Related topics

- [Spectrum of the operator $z \mapsto \langle y, z \rangle\,x$ on a Hilbert space](spectrum-rank-one.md): the ordinary spectrum of the rank-one map need not reveal its nonzero modulus.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), AMS Graduate Studies in Mathematics 157 (2014), §4.3. Computing both absolute values for this operator is posed as an exercise in Problem 4.8, p. 139; (4.30), p. 138, defines the absolute value. The projection formulas above are the worked answer.
