# Optimum pipeline depth

In the busy-time and stall-time model, deeper pipelines trade a shorter cycle for longer hazard stalls, and the time per instruction is minimised at a depth whose square is proportional to the instructions per hazard.

**Theorem (Hartstein–Puzak).** In the pipeline busy-time and stall-time model, assume $t_o > 0$, $t_p > 0$, $\alpha > 0$, $N_I \ge 1$, $N_H \ge 1$ and $\gamma > 0$, and regard the time per instruction

$$f(p) = \Big(\frac{t_o}{\alpha} + \frac{\gamma N_H}{N_I}\,t_p\Big) + \frac{t_p}{\alpha\,p} + \frac{\gamma N_H}{N_I}\,t_o\,p$$

as a function of a real depth $p > 0$. Then $f$ has a unique minimiser $p_{\mathrm{opt}}$, given by

$$p_{\mathrm{opt}}^2 = \frac{N_I\,t_p}{\alpha\,\gamma\,N_H\,t_o}.$$

Consequently the optimum depth increases when hazards are rarer (larger $N_I/N_H$), when the latch overhead $t_o$ shrinks relative to the logic delay $t_p$, when the degree of superscalar processing $\alpha$ decreases, and when hazards stall a smaller fraction $\gamma$ of the pipeline.

*Boundaries.* The statement is about the real relaxation of the depth; a real design has an integer number of stages, and choosing one is outside the statement. If $\gamma N_H = 0$ (no hazard stalls), $f$ is strictly decreasing in $p$ and has no minimiser: the model then always favours a deeper pipeline. The formula is a consequence of the model only; the optimum depths the source reports for particular workloads (SPEC, legacy and modern applications) come from trace-driven simulation and fitted parameters, and are empirical estimates, not theorems.

## Depends on

- [Pipeline busy-time and stall-time model](pipeline-busy-and-stall-time-model.md)

## Proof depends on

- [Pipeline busy-time and stall-time model](pipeline-busy-and-stall-time-model.md)

## Expansion

Write $f(p) = a + b/p + c\,p$ with $a = t_o/\alpha + (\gamma N_H/N_I)t_p$, $b = t_p/\alpha > 0$ and $c = \gamma N_H t_o/N_I > 0$. (1) $f'(p) = -b/p^2 + c$, which is negative for $p < \sqrt{b/c}$ and positive for $p > \sqrt{b/c}$, so $f$ strictly decreases and then strictly increases and $p = \sqrt{b/c}$ is its unique minimiser on $(0,\infty)$. (2) $b/c = (t_p/\alpha)\cdot N_I/(\gamma N_H t_o) = N_I t_p/(\alpha\gamma N_H t_o)$, which is the stated $p_{\mathrm{opt}}^2$. (3) The monotone dependences are read off this closed form: $p_{\mathrm{opt}}$ is increasing in $N_I/N_H$ and in $t_p/t_o$, and decreasing in $\alpha$ and in $\gamma$. (4) If $c = 0$, then $f'(p) = -b/p^2 < 0$ everywhere, so there is no minimiser.

## Sources

- A. Hartstein and T. R. Puzak, "The optimum pipeline depth for a microprocessor", *Proceedings of the 29th Annual International Symposium on Computer Architecture (ISCA 2002)*, IEEE, 2002, pp. 7–13, doi:[10.1109/ISCA.2002.1003557](https://doi.org/10.1109/ISCA.2002.1003557); open copy on a Carnegie Mellon University course page: <https://www.cs.cmu.edu/afs/cs/academic/class/15740-f02/public/doc/discussions/uniprocessors/technology/hartsteina_optimum_pipeline.pdf>. Section 2: Eq. (8) and the optimum (9), $p_{\mathrm{opt}}^2 = N_I t_p/(\alpha\gamma N_H t_o)$, obtained by differentiating (8); the four monotone dependences listed after Eq. (9). Sections 3–5 (simulation results) are empirical.
- A. Hartstein and T. R. Puzak, "Optimum power/performance pipeline depth", *Proceedings of the 36th International Symposium on Microarchitecture (MICRO-36 2003)*, IEEE, 2003, pp. 117–125, doi:[10.1109/MICRO.2003.1253188](https://doi.org/10.1109/MICRO.2003.1253188); open copy of the proceedings paper at the University of California, Irvine: <https://www.cecs.uci.edu/~papers/micro03/pdf/hartstein-OptimumPower.pdf>. Section 2, Eqs. (1)–(2): the optimum depth with performance as the metric, obtained by setting the derivative of Eq. (1) with respect to $p$ to zero, $p_{\mathrm{opt}}^2 = N_I t_p/(\alpha\gamma N_H t_o)$.
