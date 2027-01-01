# Maximal adjoint of the compactly supported realization

On an open interval $I=(a,b)$ let $p,r>0$ almost everywhere and let $1/p,q,r$ be real and locally integrable. Work in $H=L^2(I,r\,dx;\mathbb C)$. Write $f^{[1]}=pf'$ and $\tau f=r^{-1}(-(f^{[1]})'+qf)$. Let $D_{\max}$ consist of the $f\in H$ having representatives for which $f,f^{[1]}$ are locally absolutely continuous and $\tau f\in H$. Define $T_c f=\tau f$ on the members of $D_{\max}$ supported in compact subsets of $I$. Then $T_c$ is symmetric and densely defined, and its Hilbert adjoint is exactly the maximal realization:

$$D(T_c^*)=D_{\max},\qquad T_c^*h=\tau h\quad(h\in D_{\max}).$$

No condition on either endpoint trace is imposed in this adjoint domain. In particular, the initial domain here is not defined by requiring the representatives to be smooth.

## Depends on

- [Symmetric operator](../../../../operator-theory/symmetric-and-closed-unbounded-operators/symmetric-operator.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on


- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integrate by parts on a compact interval containing the support of the trial function, applying the real theorem to real and imaginary parts. There is no endpoint contribution. Thus each $h\in D_{\max}$ has the adjoint pairing with $\tau h$, and the compact restriction is symmetric.
- [The adjoint of a partial linear map](../../../../operator-theory/spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): for the reverse implication start with a pairing $\langle h,T_cf\rangle=\langle k,f\rangle$, without presuming uniqueness of $k$. Subtract a local-AC particular solution of $\tau\tilde h=k$. The resulting functional on compactly supported forcing annihilates the common kernel of its two moments against real homogeneous solutions. It therefore factors through the two-dimensional moment map (Lemma 9.3), so $h-\tilde h$ is a homogeneous solution. In particular $k=\tau h$ is unique. Taking $h=0$ gives $D(T_c)^\perp=\{0\}$, hence density, before identifying the Hilbert adjoint.
- [Inhomogeneous Sturm–Liouville initial-value problem](sturm-liouville-inhomogeneous-ivp.md)
- [Constancy of the modified Sturm–Liouville Wronskian](constant-sturm-liouville-wronskian.md)
- [Variation of parameters for the Sturm–Liouville equation](sturm-liouville-variation-of-parameters.md)
- [Compactly supported solutions for forcing with two vanishing moments](compact-forcing-with-zero-moments.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=232), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1)–(9.3), pp. 217–218, (9.11), Lemma 9.4, (9.13), pp. 220–221. The reverse inclusion uses variation of parameters (9.10), pp. 219–220, and the finite family of moment functionals in (9.14) and its proof.
