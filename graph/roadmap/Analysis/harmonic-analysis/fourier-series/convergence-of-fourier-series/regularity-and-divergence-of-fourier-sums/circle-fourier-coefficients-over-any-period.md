# Circle Fourier coefficients over any period

Let $T>0$, let $m$ be Haar probability measure on $G=\mathbb R/T\mathbb Z$, and write $[t]$ for the class of $t\in\mathbb R$ in $G$. For $n\in\mathbb Z$ let $e_n([t])=\exp(2\pi i nt/T)$.

For any complex normed vector space $E$, function $f:G\to E$, integer $n$ and real $a$, the Fourier coefficient at $n$ satisfies

$$
\widehat f(n)=\int_G e_{-n}(x)f(x)\,dm(x)
=\frac1T\int_a^{a+T} e^{-2\pi i nt/T}f([t])\,dt.
$$

The products with values of $f$ denote scalar multiplication. The interval integral uses Lebesgue measure on $(a,a+T]$. Each Bochner integral is read as zero if its integrand is not integrable or if $E$ is not complete.

## Sources

- The Mathlib Community, [`fourierCoeff_eq_intervalIntegral`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L301-L308).
