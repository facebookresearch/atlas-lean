# Well-posedness of the multidimensional Hughes pedestrian model

This node covers existence, uniqueness and stability of solutions of the Hughes pedestrian model on bounded domains of $\mathbb{R}^d$, $d \ge 2$, beyond the one-dimensional theory of the turning-curve pages, and the regularized versions of the model used as approximations.

The problem is the Hughes system $\partial_t \rho - \operatorname{div}(\rho\, v(\rho)^2 \nabla \phi) = 0$, $v(\rho)|\nabla \phi| = 1$ on a bounded domain $\Omega$ with $\phi = 0$ on $\partial\Omega$. Di Francesco, Markowich, Pietschmann and Wolfram describe the difficulty: "the vector field $\nabla \phi$ may clearly develop discontinuities in subsets of $\Omega$ which may vary in time. In general, the subsets of discontinuity of $\nabla \phi$ depend on $\rho$ non-linearly and non–locally" (Section 1.2), and "for the unique viscosity solution $\phi$ of the eikonal equation (1b), no more regularity than Lipschitz continuity can be expected" (Section 1).

**Status.** As of 2011, Di Francesco, Markowich, Pietschmann and Wolfram wrote: "A successful attempt to develop a mathematical theory for the model (1) has never been carried out so far" (Section 1.2); they proved existence and uniqueness of entropy solutions for a regularized model in one space dimension. As of 2012, Amadori and Di Francesco reported that for the regularized model (their (3)) the one-dimensional well-posedness result "has been proven for the Cauchy problem in many dimensions as a consequence of the results in [10]", their [10] being the paper of Colombo, Garavello and Lécureux-Mercier (Section 1). The existence results of Amadori, Goatin and Rosini (2014) concern "the one dimensional version of Hughes' model" (Section 1).

## Depends on

- [Hughes macroscopic pedestrian flow model](hughes-macroscopic-pedestrian-flow-model.md)
- [Turning-curve reduction of the one-dimensional Hughes pedestrian model](one-dimensional-hughes-turning-curve-formulation.md)

## Proof depends on

- [Hughes macroscopic pedestrian flow model](hughes-macroscopic-pedestrian-flow-model.md)
- [Existence of weak entropy solutions for the one-dimensional Hughes model](one-dimensional-hughes-riemann-and-wave-front-existence.md)

## Expansion

A full expansion would split this node into pages for: (1) the regularized model of Di Francesco, Markowich, Pietschmann and Wolfram with elliptic coupling (their (8) and (11)) and its one-dimensional existence and uniqueness theorems (their Theorems 2.9 and 2.11), and their alternative regularization (7), for which they sketch an existence proof (their Section 4); (2) the multidimensional Cauchy problem for the regularized model (3) of Amadori and Di Francesco through the framework of Colombo, Garavello and Lécureux-Mercier; (3) a precise notion of solution for the original system in several space dimensions, with a source that states it; and (4) existence, uniqueness or stability results for that notion, each with its own settling source.

## Sources

- [M. Di Francesco, P. A. Markowich, J.-F. Pietschmann, and M.-T. Wolfram, On the Hughes' model for pedestrian flow: the one-dimensional case, *J. Differential Equations* 250 (2011), 1334–1362](https://doi.org/10.1016/j.jde.2010.10.015), Sections 1, 1.2 and 1.3, Theorems 2.9 and 2.11, and Section 4 (numbering of the authors' accepted manuscript).
- [D. Amadori and M. Di Francesco, The one-dimensional Hughes model for pedestrian flow: Riemann-type solutions, *Acta Math. Sci.* 32 (2012), 259–280](https://doi.org/10.1016/S0252-9602(12)60016-2), Section 1.
- [D. Amadori, P. Goatin, and M. D. Rosini, Existence results for Hughes' model for pedestrian flows, *J. Math. Anal. Appl.* 420 (2014), 387–406](https://doi.org/10.1016/j.jmaa.2014.05.072), Section 1.
