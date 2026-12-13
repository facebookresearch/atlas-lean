# Coefficient profiles for fractional singularities

Let $\mathcal I$ be the imaginary axis oriented from $-i\infty$ to $+i\infty$. Use the principal power $w^\lambda$, with $0^\lambda=0$. The profile takes values in $\mathbb C$ and is defined only on the displayed parameter ranges. Parametrize the contour by $w=it$, $t\in\mathbb R$: its integrals are represented by Lebesgue–Bochner integrals over $\mathbb R$, with prefactor $1/(2\pi)$ because $dw=i\,dt$. Define the coefficient profile on the following two ranges:

$$
S_\lambda(x)=\frac{1}{2\pi i}\int_{\mathcal I}
\begin{cases}
\exp(w-xw^\lambda), & 0<\lambda<1,\ x>0,\\
\exp(w^\lambda-xw), & 1<\lambda<2,\ x\in\mathbb R
\end{cases}
\,dw.
$$

## Expansion

Statement prerequisites:

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.11.2, Eq. (102), first branch, and Theorem IX.16(i)–(ii), Eqs. (103)–(104), printed p. 709; the rescaled integrals before the termwise expansions in the proof, printed p. 710](https://ac.cs.princeton.edu/home/AC.pdf). The profile uses those integrands on the upward imaginary axis, not the series in Eq. (106) or the printed ray angles.
- [Author errata, printed pp. 708–709](https://ac.cs.princeton.edu/errata). The centred profile uses the integral throughout the real window, not a density formula from Eq. (102).
- Pinned implementation inputs: Mathlib’s [`Complex.cpow` and `Complex.zero_cpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean#L24-L59) and [`integrableOn_rpow_mul_exp_neg_mul_rpow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean#L73-L74).
