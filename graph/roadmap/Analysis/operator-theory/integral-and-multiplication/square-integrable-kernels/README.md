# Square-integrable kernels

- [Recovering a kernel energy band from two imaginary-axis estimates](recovering-a-kernel-energy-band-from-two-imaginary-axis-estimates.md)
- [Entire Hilbert–Schmidt orbits with sharp horizontal growth rates](entire-hilbertschmidt-orbits-with-sharp-horizontal-growth-rates.md)

A measurable kernel on a product of two σ-finite measure spaces need not have a value that is meaningful at any chosen point. Its square integral nevertheless controls an operator between the two complex $L^2$ spaces. The Hilbert–Schmidt norm recovers the kernel norm exactly, so the operator determines the kernel up to a product null set. For three σ-finite measure spaces, composition can be described directly on kernels: integrate the product of a row and a column over their common measure space. Neither continuity of the kernels nor a choice of coordinates in the $L^2$ spaces is needed.
- [Dyadic tests for the trace of a positive integral kernel](dyadic-diagonal-tests-for-positive-integral-kernels.md)

- [Dimension threshold for a cutoff free resolvent](dimension-threshold-for-a-cutoff-free-resolvent.md)
- [Operators determined by square-integrable kernels](operators-and-kernel-norms.md): construction on classes, compactness, and the two operator norms.
- [Hilbert–Schmidt kernel criterion on a separable $L^2$ space](hilbert-schmidt-kernel-criterion.md): which operators admit a square-integrable kernel.
- [Exact Hilbert–Schmidt norm of a weighted interval Dirichlet inverse](hilbert-schmidt-norm-of-a-weighted-dirichlet-inverse.md)
- [Rectangle tests for a positivity-preserving integral operator](rectangle-tests-for-positivity-of-an-integral-kernel.md)
- [For a positivity-preserving bounded operator on $L^2(\mathbb R^n)$ represented by a locally integrable kernel on bounded compactly supported inputs, the kernel has a real nonnegative integral over every product of bounded measurable sets](positivity-preservation-gives-nonnegative-rectangle-integrals.md)
- [A locally integrable function on $\mathbb R^n\times\mathbb R^n$ with a real nonnegative integral over every product of bounded measurable sets is real and nonnegative almost everywhere](nonnegative-rectangle-integrals-give-a-nonnegative-kernel.md)
- [A bounded operator on $L^2(\mathbb R^n)$ represented on bounded compactly supported inputs by an almost everywhere nonnegative locally integrable kernel preserves positivity](a-nonnegative-kernel-gives-positivity-preservation.md)
- [Composition through the shared measure space](composition-through-the-shared-space.md): the product kernel, its norm estimate, and its action on an input function.
- [Resolvent kernel of the periodic momentum operator](resolvent-kernel-of-the-periodic-momentum-operator.md)
- [Diagonal Green kernel tests](diagonal-green-kernel-tests/README.md)
- [Eigenfunction expansions of integral kernels](eigenfunction-expansions-of-integral-kernels/README.md)

## The radial logarithmic kernel

Let $\mu$ be the measure on $[0,1]$ given by $d\mu(t)=t\,dt$, and $H=L^2([0,1],\mu)$, a complex Hilbert space. For $f\in H$ and $s\in\,]0,1]$, put

$$
Tf(s)=\ln(s)\int_0^s f(t)\,d\mu(t)+\int_s^1\ln(t)\,f(t)\,d\mu(t).
$$

This is the operator of the real, symmetric, square-integrable kernel $k(s,t)=\ln(\max\{s,t\})$ away from $(0,0)$, with $k(0,0)=0$. The [square-integrable kernel theorem](operators-and-kernel-norms.md) gives continuity and compactness of the linear operator $T$ on $H$; Paulin’s solution to E.31(1), p. 163, gives its self-adjointness. For every $f\in H$, the function $Tf$ is continuous on $]0,1]$, satisfies $Tf(1)=0$ and extends continuously to $s=0$; if $Tf=\lambda f$ with $\lambda\neq0$, then the class of $f$ has a smooth representative. Zero is not an eigenvalue of $T$, and each eigenvalue has multiplicity one. There are a Hilbert basis $(e_n)_{n\in\mathbb N}$ of $H$ and pairwise distinct nonzero real numbers $(\lambda_n)_{n\in\mathbb N}$ with $Te_n=\lambda_ne_n$.

Source: Frédéric Paulin, [*Compléments de théorie spectrale et d’analyse harmonique* (2018–19), E.31, p. 139](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=139), and its [solution, pp. 163–164](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=163), which shows the injectivity and the multiplicity one.
