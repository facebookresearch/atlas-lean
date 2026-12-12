# Two explicit inverses for convolution with the decaying exponential

Let the unknown $u$ belong to $L^2(\mathbb R)$ and write $(Ku)(x)=\int_{\mathbb R}e^{-|x-y|}u(y)\,dy$. The following equations have the indicated unique solutions up to equality almost everywhere:

| Equation | Solution |
| --- | --- |
| $\tfrac12 Ku(x)=e^{-x^2/2}$ | $u(x)=(2-x^2)e^{-x^2/2}$ |
| $Ku(x)=xe^{-\lvert x\rvert}$ | $u(x)=\operatorname{sgn}(x)e^{-\lvert x\rvert}$ |

In the second row the value of the unknown at zero does not affect the integral. Both equations for the output hold at every real $x$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the unknown is a square-integrable equivalence class.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for fixed $x$, apply the inequality in real $L^2$ to $y\mapsto e^{-|x-y|}$ and $|u|$ to get absolute convergence of the defining integral.
- [Radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md): at $z=-1$ in dimension one this resolvent is $K/2=(1-\partial_x^2)^{-1}$ on $L^2(\mathbb R)$ with range $H^2(\mathbb R)$. Thus for a target $v$ in that range the inverse input for $K/2$ is $v-v^{\prime\prime}$, and for $K$ it is $(v-v^{\prime\prime})/2$; the inverse identity gives existence as well as uniqueness. The first target is smooth with square-integrable derivatives through order two, and its second derivative is $(x^2-1)e^{-x^2/2}$. For the second target $v(x)=xe^{-|x|}$, both $v$ and $v^\prime=(1-|x|)e^{-|x|}$ are continuous through zero. Its classical second derivative off zero is $(x-2\operatorname{sgn}x)e^{-|x|}$. Integration by parts against a compactly supported smooth test on the two half-lines gives this same derivative weakly: the boundary terms cancel since both traces match. All three functions are square integrable, so $v\in H^2$. Substitution now yields the second row.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for $x$ in a fixed bounded interval, $e^{-|x-y|}|u(y)|$ is bounded by a constant times $e^{-|y|}|u(y)|$, integrable by Cauchy–Schwarz. Continuity of the integral in $x$ follows by dominated convergence, upgrading its almost-everywhere equality to the continuous target into equality everywhere.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=218), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 5.3, Problem 10(a,h), printed p. 208. Finding the inputs explicitly is posed as an exercise in these two parts. The proof uses the whole-line resolvent kernel from Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=215), §7.5, (7.50) and (7.58), printed pp. 202–203.
