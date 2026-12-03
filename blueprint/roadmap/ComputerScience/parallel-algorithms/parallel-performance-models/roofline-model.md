# Roofline model

For real numbers $\pi$ and $\beta$, the **roofline** is the function

$$P(I) = \min(\pi,\ \beta I)$$

of a real number $I$, defined for all real $\pi$, $\beta$ and $I$. It is read for a machine with peak floating-point rate $\pi > 0$ (operations per second) and peak memory bandwidth $\beta > 0$ (bytes per second), at a kernel's **operational intensity** $I > 0$, in operations per byte of memory traffic: a kernel that performs $W > 0$ floating-point operations and moves $Q > 0$ bytes between main memory (DRAM) and the processor's caches, after cache filtering, has $I = W/Q$.

## Remarks

Williams, Waterman and Patterson (Section 3) define the model for a machine and a kernel: operational intensity means operations per byte of DRAM traffic, the bytes that go to main memory after they have been filtered by the cache hierarchy, and the attainable floating-point performance is the minimum of the peak floating-point performance and the peak memory bandwidth times the operational intensity. The formula above is defined for all real arguments; only positive ones have that reading.

Its graph on log–log axes is a sloped line $\beta I$ (the memory-bandwidth roof) that meets the horizontal line $\pi$ (the compute roof) at the **ridge point** $I^\ast = \pi/\beta$. A kernel with $I < I^\ast$ is **memory bound** and one with $I \ge I^\ast$ is **compute bound** on that machine. The bound that justifies the picture, and the characterization of the two regimes, are [the roofline bound](roofline-bound.md).

Operational intensity counts traffic between the caches and memory, after cache filtering, not the operands an algorithm touches; it therefore depends on the implementation, the problem size and the cache, as well as on the algorithm. Refinements of the model add lower ceilings below each roof for optimizations that a kernel does not use (vectorization, balanced multiply–add, unit-stride access, memory affinity).

## Sources

- S. W. Williams, A. Waterman and D. A. Patterson, *Roofline: An Insightful Visual Performance Model for Floating-Point Programs and Multicore Architectures*, Technical Report UCB/EECS-2008-134, EECS Department, University of California at Berkeley, 17 October 2008, Section 3, "The Roofline Model" (operational intensity as operations per byte of DRAM traffic after cache filtering; Attainable GFlops/sec = Min(Peak Floating Point Performance, Peak Memory Bandwidth × Operational Intensity); the ridge point) and Section 4, "Adding Ceilings to the Model". Published as "Roofline: an insightful visual performance model for multicore architectures", *Communications of the ACM* 52(4) (2009), 65–76, doi:10.1145/1498765.1498785; the section numbers given here are those of the report. <https://www2.eecs.berkeley.edu/Pubs/TechRpts/2008/EECS-2008-134.pdf>
