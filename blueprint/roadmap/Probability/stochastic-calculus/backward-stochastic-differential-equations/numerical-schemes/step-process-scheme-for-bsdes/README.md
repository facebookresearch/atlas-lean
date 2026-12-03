# Step-process scheme for BSDEs

For a decoupled forward–backward equation whose forward part is a diffusion $X$ and whose backward part has a terminal value
$\Phi(X)$ depending on the whole path, Zhang's scheme approximates both components of the backward solution $(Y, Z)$ by step
processes on a partition $\pi$ of $[0, T]$: going backward, each step solves a BSDE with zero generator on one interval, with
the driver evaluated at the left end of the next step and the $Z$-component averaged over that step.

## Idea

The driver is frozen on each interval, so each step only involves a BSDE with zero generator. The value

$$
\frac{1}{\Delta t_{i+1}}E[\int_{t_i}^{t_{i+1}}Z^{\pi}_r\,dr \mid \mathcal F_{t_i}]
$$

is an $\mathcal F_{t_i}$-measurable average of $Z^{\pi}$ over the next
interval. Zhang's error analysis of the scheme is in the source (see Sources).

## Statements

- [Step-process scheme](step-process-scheme.md)
- [Decoupled FBSDE with a path-dependent terminal value](decoupled-fbsde-with-a-path-dependent-terminal-value.md)
- [Euler scheme for the forward diffusion](euler-scheme-for-the-forward-diffusion.md)

## Sources

- J. Zhang, "A numerical scheme for BSDEs", *The Annals of Applied Probability* 14(1):459–488, 2004, <https://doi.org/10.1214/aoap/1075828058>, Sections 2, 4 and 5.
