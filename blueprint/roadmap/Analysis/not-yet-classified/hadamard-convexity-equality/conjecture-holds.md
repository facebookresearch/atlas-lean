# Conjecture holds

Resolved true: The problem book's Update 2.18 says London gave a positive answer by constructing
f(z)=(1-z)exp(alpha z+beta z^2+gamma z^3) with b(2+0)=b(2-0)=0, where b(r)=(d/dlog r)^2 log
M(r,f). This f is entire, and it is transcendental for the nonzero exponent the construction
needs (the exponent-free case 1-z has b>0). Problem 2.18 states that log M(r) is analytic in r
except at isolated points. That gives the Lean target's punctured one-sided
twice-differentiability, so the target's one-sided Tendsto to 0 at r=2 is witnessed. The primary
paper is paywalled and was not read. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Hayman and Lingham, Research Problems in
Function Theory, arXiv:1809.07200, Problem 2.18 and Update 2.18,
https://arxiv.org/html/1809.07200; R. R. London, A note on Hadamard's three circles theorem,
Bull. London Math. Soc. 9 (1977), no. 2, 182-185, https://doi.org/10.1112/blms/9.2.182. Moved
from `OpenConjectures/Analysis/HadamardConvexityEquality`.
