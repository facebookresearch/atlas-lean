# Roofline model

Consider a computational kernel that performs $W > 0$ floating-point operations and moves $Q > 0$ bytes between main memory (DRAM) and the processor's caches, and a machine with peak floating-point rate $\pi > 0$ (operations per second) and peak memory bandwidth $\beta > 0$ (bytes per second). The kernel's **operational intensity** is $I = W/Q$, in operations per byte of memory traffic, and the machine's **roofline** is the function

$$P(I) = \min(\pi,\ \beta I), \qquad I > 0 .$$

Its graph on log–log axes is a sloped line $\beta I$ (the memory-bandwidth roof) that meets the horizontal line $\pi$ (the compute roof) at the **ridge point** $I^\ast = \pi/\beta$. A kernel with $I < I^\ast$ is **memory bound** and one with $I \ge I^\ast$ is **compute bound** on that machine. The bound that justifies the picture, and the characterization of the two regimes, are [the roofline bound](roofline-bound.md).

Operational intensity counts traffic between the caches and memory, after cache filtering, not the operands an algorithm touches; it therefore depends on the implementation, the problem size and the cache, as well as on the algorithm. Refinements of the model add lower ceilings below each roof for optimizations that a kernel does not use (vectorization, balanced multiply–add, unit-stride access, memory affinity).

## Sources

- S. W. Williams, A. Waterman and D. A. Patterson, *Roofline: An Insightful Visual Performance Model for Floating-Point Programs and Multicore Architectures*, Technical Report UCB/EECS-2008-134, EECS Department, University of California at Berkeley, 17 October 2008, Section 3, "The Roofline Model" (operational intensity as operations per byte of DRAM traffic after cache filtering; Attainable GFlops/sec = Min(Peak Floating Point Performance, Peak Memory Bandwidth × Operational Intensity); the ridge point) and Section 4, "Adding Ceilings to the Model". Published as "Roofline: an insightful visual performance model for multicore architectures", *Communications of the ACM* 52(4) (2009), 65–76, doi:10.1145/1498765.1498785; the section numbers given here are those of the report. <https://www2.eecs.berkeley.edu/Pubs/TechRpts/2008/EECS-2008-134.pdf>
