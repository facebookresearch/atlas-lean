# Linear–nonlinear spike model

**Definition (Paninski, §1, equation (1)).** Let $X$ be a random stimulus in a finite-dimensional real inner product space, and let $S\in\{0,1\}$ indicate whether a spike occurs. Choose linearly independent filter vectors $k_1,\ldots,k_r$, with $r\ge 1$, and a nonconstant measurable function $f:\mathbb{R}^r\to[0,1]$. The binary response follows a linear–nonlinear spike model with these filters and response function $f$ if

$$
\mathbb{P}(S=1\mid X)=f\bigl(\langle k_1,X\rangle,\ldots,\langle k_r,X\rangle\bigr)
$$

almost surely. The filter subspace is the span of $k_1,\ldots,k_r$.

## Sources

- L. Paninski, *Convergence Properties of Some Spike-Triggered Analysis Techniques*, NeurIPS 2002 proceedings version, §1, equation (1) and the paragraph following it. <https://proceedings.neurips.cc/paper_files/paper/2002/file/4aecfbe5d21e3f7912bf8eb29124423a-Paper.pdf>. Journal version: *Convergence properties of three spike-triggered analysis techniques*, Network: Comput. Neural Syst. 14 (2003), 437–464. <https://doi.org/10.1088/0954-898x_14_3_304>
