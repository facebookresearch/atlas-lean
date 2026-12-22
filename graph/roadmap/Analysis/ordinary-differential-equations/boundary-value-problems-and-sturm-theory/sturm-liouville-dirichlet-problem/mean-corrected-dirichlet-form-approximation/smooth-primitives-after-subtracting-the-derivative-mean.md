# Smooth primitives after subtracting the derivative mean

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and let $f:\mathbb R\to\mathbb K$ represent an element of $H^1_0(0,\pi)$: $f$ is absolutely continuous on $[0,\pi]$, $f,f'\in$ [$L^2(0,\pi)$](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md), and $f(0)=f(\pi)=0$.

If $g_n:\mathbb R\to\mathbb K$, indexed by $n\in\mathbb N$, are smooth functions on $[0,\pi]$ tending to $f'$ in $L^2(0,\pi)$, put

$$h_n(t)=g_n(t)-\frac1\pi\int_0^\pi g_n(y)\,dy,\qquad f_n(x)=\int_0^x h_n(t)\,dt.$$

Then $f_n$ are smooth on $[0,\pi]$ with $f_n(0)=f_n(\pi)=0$, and converge to $f$ in energy norm: $(\|f_n-f\|_2^2+\|f'_n-f'\|_2^2)^{1/2}\to0$ as $n\to\infty$.

## Remarks

The source's claims beyond the statement above. The source works in the complex space $L^2(0,\pi)$, whose inner products conjugate their first argument, and uses this approximation to prove the inclusion $\{f\in H^1(0,\pi)\mid f(0)=f(\pi)=0\}\subseteq H_A$, where $H_A$ is the completion of $\{f\in C^2[0,\pi]\mid f(0)=f(\pi)=0\}$ in the norm given by (2.55); there the $f_n$ are taken twice continuously differentiable and vanishing at both ends (Teschl, 2014, 2nd ed., §2.3, (2.52)–(2.55), pp. 78–79).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=91), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, converse approximation at the end of part (ii) of the example, across pp. 78–79, with (2.55); §2.7, (2.117)–(2.121), p. 95.
