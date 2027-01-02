# Brydges–Federbush exponential Debye screening theorem for classical Coulomb systems

For a classical continuum Coulomb system at low density or high temperature, the infinite-volume correlation functions exist and cluster exponentially: the long-range parts of the $r^{-1}$ interaction are screened, leaving an effectively exponentially decaying interaction between charge clouds.

Consider finitely many species $\alpha$ of classical particles in $\mathbb{R}^3$ with charges $e_\alpha\ne0$, activities $z_\alpha>0$ and inverse temperature $\beta>0$, interacting by the Coulomb potential $e_\alpha e_{\alpha'}/(4\pi|x-y|)$ together with short-range forces, in the class of short-distance interactions and regularizations specified by Brydges and Federbush; charge symmetry is not assumed. The grand-canonical correlation functions are first defined in bounded cubes $\Lambda\subset\mathbb{R}^3$.

*Theorem.* At low density or high temperature, in the regime specified by the source:

1. the grand-canonical correlation functions of cubes $\Lambda\uparrow\mathbb{R}^3$ converge to infinite-volume correlation functions;
2. the infinite-volume correlation functions cluster exponentially: truncated correlations of local observables separated by a distance $|x|$ decay like $e^{-m|x|}$ for some $m>0$, in contrast with the $|x|^{-1}$ decay of the bare interaction.

## Context

Research-level mathematical physics. Debye–Hückel theory predicts that a charge in an electrolyte is screened, its mean potential decaying like $e^{-\kappa r}/r$ with $\kappa$ the inverse Debye length ([Debye–Hückel screened potential around an ion](debye-hueckel-screened-potential.md)), a belief of long standing among physicists. Brydges and Federbush prove exponential clustering for the continuum system, extending to continuous configurations, essentially arbitrary short-range forces and charge species the result that Brydges obtained for a special lattice Coulomb system. The proof uses methods from constructive quantum field theory: the sine-Gordon transformation and the Glimm–Jaffe–Spencer expansion about mean-field theory. Identifying the exact decay rate with the inverse Debye length in the limit of small plasma parameter is a refinement of this result.

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the Boltzmann factor via the sine-Gordon transformation as a Gaussian integral over a random field with covariance the regularized Coulomb kernel, so the grand partition function becomes a sine-Gordon-type functional integral. Expanding about mean-field theory produces a massive Gaussian field whose mass is the inverse Debye length; the remainder is controlled by a cluster expansion in cubes of side comparable to the Debye length and a Mayer expansion that resums the cube interactions. Exponential decay of the resulting polymer activities gives the clustering of all correlations. A good expansion copies the exact class of short-range interactions, the smallness condition and the decay rate from the source into the statement, and adds planned pages for Gaussian measures on distributions with positive definite covariance, the sine-Gordon representation of the Coulomb gas and convergent polymer expansions.

## Sources

- D. C. Brydges and P. Federbush, *Debye screening*, Communications in Mathematical Physics 73 (1980), no. 3, 197–246, doi:10.1007/bf01197700.
- D. C. Brydges, *A rigorous approach to Debye screening in dilute classical Coulomb systems*, Communications in Mathematical Physics 58 (1978), 313–350, doi:10.1007/bf01614227 (the lattice Coulomb gas).
