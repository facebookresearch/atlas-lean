# Spike-conditional density of the filter coordinate

**Lemma (Paninski, §2.1, equation (7)).** Let $X$ be a random stimulus in a finite-dimensional real inner product space, let $k$ be a unit filter vector, and let $S\in\{0,1\}$ indicate a spike. Suppose $\mathbb{P}(S=1\mid X)=f(\langle k,X\rangle)$ almost surely for a measurable function $f:\mathbb{R}\to[0,1]$, with $\mathbb{P}(S=1)>0$. If the filter coordinate $T=\langle k,X\rangle$ has Lebesgue density $p_T$, then its law conditional on $S=1$ has Lebesgue density

$$
t\longmapsto \frac{f(t)p_T(t)}{\displaystyle\int_{\mathbb{R}} f(u)p_T(u)\,du}.
$$

## Depends on

- [Linear–nonlinear spike model](linear-nonlinear-spike-model.md)

## Sources

- L. Paninski, *Convergence Properties of Some Spike-Triggered Analysis Techniques*, NeurIPS 2002 proceedings version, §2.1, equation (7). <https://proceedings.neurips.cc/paper_files/paper/2002/file/4aecfbe5d21e3f7912bf8eb29124423a-Paper.pdf>. Journal version: *Convergence properties of three spike-triggered analysis techniques*, Network: Comput. Neural Syst. 14 (2003), 437–464. <https://doi.org/10.1088/0954-898x_14_3_304>
