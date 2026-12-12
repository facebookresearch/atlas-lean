# Imaginary-axis resolvent remainders detect domains of powers

Let $A$ be self-adjoint on a separable complex Hilbert space, let $n\ge1$ be an integer, and suppose only $v\in D(A^{n-1})$, with $A^0=I$. For $y>0$ set $z=iy$, $R(z)=(A-zI)^{-1}$, and form the remainder after the first $n$ known coefficients:

$$
S_n(y)=z^{n+1}\left(R(z)v+\sum_{j=0}^{n-1}\frac{A^jv}{z^{j+1}}\right).
$$

Then $\|S_n(y)\|$ increases non-strictly as $y$ increases. It stays bounded as $y\to\infty$ if and only if $v\in D(A^n)=D(|A|^n)$. In this case $S_n(y)\to -A^n v$ in Hilbert norm and $\sup_{y>0}\|S_n(y)\|=\|A^n v\|$. Otherwise the norms tend to infinity. For $n=1$ the test uses only $v$ and its resolvent, without any prior domain hypothesis.

## Depends on

- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): write $\mu_v(B)=\langle v,P_A(B)v\rangle$ for the positive scalar spectral measure. The power $A^n$ has domain precisely the vectors with $\int |\lambda|^{2n}\,d\mu_v<\infty$; the same criterion defines the power of the positive modulus $|A|$.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): all powers use their operator domains. For the displayed subtraction only powers through $n-1$ need to be applied to $v$.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): in scalar spectral coordinates the finite geometric identity gives the remainder multiplier $z\lambda^n/(\lambda-z)$, without taking $A^nv$ separately. For fixed $y$ this multiplier grows at most as $y|\lambda|^{n-1}$, so it acts on $v$ under the stated hypothesis. Its squared norm on $v$ is exactly $\int y^2|\lambda|^{2n}/(\lambda^2+y^2)\,d\mu_v(\lambda)$. The squared form of the scalar multiplier accounts for both the exponent and the absence of any sign restriction on $A$.
- [Monotone convergence theorem](../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the integrand increases to $|\lambda|^{2n}$ for each real $\lambda$. Apply monotone convergence along the integers and monotonicity in all positive $y$ to identify the supremum with the full moment, including when this moment is infinite.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): when the moment is finite, $z\lambda^n/(\lambda-z)+\lambda^n=\lambda^{n+1}/(\lambda-z)$. Its squared modulus tends to zero and is bounded by $|\lambda|^{2n}$ on the imaginary axis. Dominated convergence gives the vector limit. In particular the next coefficient is recovered from a bounded remainder rather than assumed to exist.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Problems 3.7–3.8, (3.59)–(3.60), printed p. 111; spectral domain and norm formulas (3.26) and (3.30), pp. 103–104. The forward sectorial resolvent expansion is posed as an exercise in Problem 3.8. The monotone imaginary-axis norm test under only the preceding domain hypothesis, including its converse, is a deduction from those formulas.
