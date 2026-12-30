# Schwartz functions vanishing at zero are dense but not a core for the line Laplacian

On complex $L^2(\mathbb R)$ let $H_0u=-u''$ with domain $H^2(\mathbb R)$, with weak derivatives. Write $\mathcal S(\mathbb R)$ for the complex-valued smooth functions whose derivatives of every order, including zero, decay faster than any inverse power, and put

$$D=\{u\in\mathcal S(\mathbb R):u(0)=0\}.$$

Then $D$ is dense in $L^2(\mathbb R)$ but is not a core for $H_0$: the graph of $H_0$ restricted to $D$ is not dense in the full graph in $L^2\oplus L^2$. The imposed condition uses the actual value of a smooth representative, not the value of an arbitrary representative of an $L^2$ class.

## Depends on

- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): the space $\mathcal S(\mathbb R)$ that defines $D$, here with $n=1$.
- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): the free operator $H_0$ on $H^2(\mathbb R)$, with weak derivatives, here with $n=1$.
- [Essentially self-adjoint operator and core](../../symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md): being a core requires recovery of the full operator on taking the graph closure.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): graph approximation means $u_j\to u$ and $u_j^{\prime\prime}\to u^{\prime\prime}$ in $L^2$.

## Proof depends on

- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): first approximate in $L^2$ by $v\in C_c^\infty(\mathbb R)$, treating real and imaginary parts separately.
- [The Gaussian is a Schwartz function](../../../distributions/schwartz-space/gaussian-mem-schwartz.md): put $v_n(x)=v(x)-v(0)e^{-n^2x^2}$. These Schwartz functions vanish at zero, and $\|v_n-v\|_2=|v(0)|n^{-1/2}\|e^{-x^2}\|_2\to0$. The Gaussian $w(x)=e^{-x^2}$ also gives a smooth vector in $H^2$ with $w(0)=1$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): on $[0,1]$ put $h(t)=t(1-t)^2$. Integrating the derivative of $u^\prime h-uh^\prime$ gives $u(0)=\int_0^1(u^{\prime\prime}h-uh^{\prime\prime})\,dt$ for every smooth $u$, since $h(0)=h(1)=h^\prime(1)=0$ and $h^\prime(0)=1$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): this bounds $|u(0)|$ by $\|h\|_{L^2(0,1)}\|u^{\prime\prime}\|_2+\|h^{\prime\prime}\|_{L^2(0,1)}\|u\|_2$. If $u_j\in D$ approximated $w$ in the graph norm, this bound for $u_j-w$ would force $1=|w(0)-u_j(0)|\to0$.

## Related topics

- [Smooth compactly supported functions are a core for the free Laplacian](test-functions-are-a-core-for-the-free-laplacian.md): in contrast, unrestricted compactly supported smooth functions are a core.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=211), AMS Graduate Studies in Mathematics 157 (2014), §7.3. The density and failure of the core property are posed as an exercise in Problem 7.11, p. 199. The free operator and domain are specified by (7.31), p. 198; compare Lemma 7.19, p. 199, for unrestricted compactly supported smooth tests. The proof above verifies Problem 7.11 directly.
