# Pipeline busy-time and stall-time model

An analytic model of the time a pipelined processor needs to run a program: useful (busy) time shrinks as the logic is cut into more stages, while the time lost to hazards grows with the length of the pipeline.

**Parameters.** A program executes $N_I \ge 1$ instructions and encounters $N_H \ge 0$ pipeline hazards (branch mispredictions, decode and execution data dependences, and the like). The processor has $p \ge 1$ pipeline stages; $t_p > 0$ is the total logic delay of the processor and $t_o > 0$ the latch overhead added by each stage boundary, so the delay of one stage is

$$t_S = t_o + \frac{t_p}{p}.$$

**Busy time.** For a scalar machine the execution unit is busy for $N_I t_S$. For a superscalar machine the model divides by $\alpha > 0$, the average number of instructions actually processed together while the execution unit is busy, so that

$$T_{BZ} = \frac{N_I}{\alpha}\Big(t_o + \frac{t_p}{p}\Big).$$

$\alpha$ is a workload-dependent average, not the issue width.

**Stall time.** The total pipeline delay is $p\,t_S = t_o p + t_p$. Hazard number $h$ stalls the execution unit for a fraction $\beta_h \in [0,1]$ of it. With $\gamma = \frac{1}{N_H}\sum_{h=1}^{N_H} \beta_h \in [0,1]$ (the average stalled fraction, defined when $N_H \ge 1$; the term below is $0$ when $N_H = 0$),

$$T_{NBZ} = \sum_{h=1}^{N_H} \beta_h\,(t_o p + t_p) = \gamma N_H\,(t_o p + t_p).$$

**Time per instruction.** The model's performance measure is $T/N_I$ with $T = T_{BZ} + T_{NBZ}$:

$$\frac{T}{N_I} = \Big(\frac{t_o}{\alpha} + \frac{\gamma N_H}{N_I}\,t_p\Big) + \frac{t_p}{\alpha\,p} + \frac{\gamma N_H}{N_I}\,t_o\,p .$$

The first term does not depend on $p$, the second decreases like $1/p$ and the third grows linearly in $p$.

*Example.* If every hazard stalls the whole pipeline ($\beta_h = 1$ for all $h$), then $\gamma = 1$ and $T_{NBZ} = N_H(t_o p + t_p)$.

*Boundaries.* This is a performance model, not a description of any particular processor: $\alpha$, $\gamma$ and $N_H/N_I$ are averages that depend on the workload and on the microarchitecture (branch prediction accuracy, for instance) and in practice are estimated from simulation or measurement. The model's form is the same for in-order and out-of-order processing; out-of-order execution changes the values of $\alpha$ and $\gamma$ (it can hide part of a stall), not the formula. The model treats $p$ as a free design variable with $t_p$ fixed, and ignores how clock skew, power or wire delay change with depth.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Hartstein and T. R. Puzak, "The optimum pipeline depth for a microprocessor", *Proceedings of the 29th Annual International Symposium on Computer Architecture (ISCA 2002)*, IEEE, 2002, pp. 7–13, doi:[10.1109/ISCA.2002.1003557](https://doi.org/10.1109/ISCA.2002.1003557); open copy on a Carnegie Mellon University course page: <https://www.cs.cmu.edu/afs/cs/academic/class/15740-f02/public/doc/discussions/uniprocessors/technology/hartsteina_optimum_pipeline.pdf>. Section 2 ("Theory"), Eqs. (1)–(8): stage delay $t_S = t_o + t_p/p$, superscalar factor $\alpha$, hazard fractions $\beta_h$, $\gamma = (1/N_H)\sum \beta_h$, and the time per instruction (8); remarks that $\alpha$ is not the issue width and that out-of-order processing changes parameter values but not the analysis.
- A. Hartstein and T. R. Puzak, "Optimum power/performance pipeline depth", *Proceedings of the 36th International Symposium on Microarchitecture (MICRO-36 2003)*, IEEE, 2003, pp. 117–125, doi:[10.1109/MICRO.2003.1253188](https://doi.org/10.1109/MICRO.2003.1253188); open copy of the proceedings paper at the University of California, Irvine: <https://www.cecs.uci.edu/~papers/micro03/pdf/hartstein-OptimumPower.pdf>. Section 2 ("Theory"), Eq. (1): the same time per instruction, restated from the 2002 paper, with its parameters described (total logic delay, latch overhead, number of stages, number of hazards, average degree of superscalar processing, weighted average fraction of the pipeline stalled by hazards).
