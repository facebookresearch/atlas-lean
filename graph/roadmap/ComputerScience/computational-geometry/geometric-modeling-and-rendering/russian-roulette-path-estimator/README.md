# Russian-roulette path estimator

In the finite-state model, each visit contributes a weighted emission.
The emission may have either sign. The criteria for its accumulated score
use the spectral radii of the transport matrix and a matrix of second moments.

- [A Russian-roulette step preserves the mean](roulette-step-preserves-mean.md)
- [Unbiasedness of the stop-state random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](stop-state-estimator-of-inverse-matrix-entries.md)
- [Unbiasedness of the visit-sum random-walk estimator of the entries of $(I - A)^{-1}$, for nonnegative $A$](visit-sum-estimator-of-inverse-matrix-entries.md)
- [Termination of finite-state roulette](finite-state-roulette-termination.md)
- [Mean of the roulette visit sum for signed emissions](roulette-mean-for-signed-emissions.md)
- [Finite variance of the roulette visit sum](finite-variance-of-the-roulette-visit-sum.md)
- [Moment thresholds for one-state roulette](one-state-roulette-moment-thresholds.md)

For the rendering context, see [The rendering equation as a fixed-point equation](../the-rendering-equation-as-a-fixed-point-equation.md).

## Sources

- For the distinction between one decision and repeated path termination: M. Pharr, W. Jakob and G. Humphreys, *Physically Based Rendering: From Theory to Implementation*, 4th ed., MIT Press, 2023, online edition, [§2.2.4](https://pbr-book.org/4ed/Monte_Carlo_Integration/Improving_Efficiency) and [§13.2.1](https://pbr-book.org/4ed/Light_Transport_I_Surface_Reflection/Path_Tracing).
- For continuation probabilities and particle weights: E. Veach, [*Robust Monte Carlo Methods for Light Transport Simulation*](https://graphics.stanford.edu/papers/veach_thesis/thesis.pdf), Stanford University PhD thesis, 1997, §2.7.2, pp. 67–69, and Appendix 4.A, pp. 121–124, especially (4.32) and (4.34).
- For the collision score in continuous transport: R. Kong and J. Spanier, [*A new proof of geometric convergence for general transport problems based on sequential correlated sampling methods*](https://pmc.ncbi.nlm.nih.gov/articles/PMC2748403/), author manuscript, §2, (3)–(6), (8)–(12), Theorem 1 and Appendix (A.7). The source uses nonnegative emission and a row or column integral bound, not the signed spectral-radius setting above. Published in *Journal of Computational Physics* 227 (2008), 9762–9777 (not read; unverified).
- For comparison with a terminal payment: H. Ji, M. Mascagni and Y. Li, [*Convergence analysis of Markov chain Monte Carlo linear solvers using Ulam–von Neumann algorithm*](https://www.cs.odu.edu/%7Eyaohang/portfolio/SINUM2013.pdf), *SIAM Journal on Numerical Analysis* 51 (2013), 2107–2122, (1.2)–(1.5), p. 2108, and Theorem 4.2, p. 2117.
- Finite-dimensional rendering: J. T. Kajiya, *The rendering equation*, SIGGRAPH 1986, *Computer Graphics* 20(4) (1986), 143–150, §4, p. 146 (not read; unverified).
- Inverse entries: G. E. Forsythe and R. A. Leibler, *Matrix inversion by a Monte Carlo method*, *Mathematical Tables and Other Aids to Computation* 4 (1950), 127–129, Theorems 1 and 2, p. 128 (not read; unverified); W. R. Wasow, *A note on the inversion of matrices by random walks*, *Mathematical Tables and Other Aids to Computation* 6 (1952), 78–81, pp. 78–79 (not read; unverified).
- Further leads: J. Spanier and E. M. Gelbard, *Monte Carlo Principles and Neutron Transport Problems* (1969), p. 62 (not read; unverified); J. M. Hammersley and D. C. Handscomb, *Monte Carlo Methods* (1964), p. 99 (not read; unverified).
