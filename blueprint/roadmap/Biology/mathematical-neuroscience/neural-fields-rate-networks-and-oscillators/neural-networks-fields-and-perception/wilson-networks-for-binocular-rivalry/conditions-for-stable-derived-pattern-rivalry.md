# Conditions for stable derived-pattern rivalry

This page concerns a four-node Wilson rate network for binocular rivalry, with learned-pattern excitation, lateral excitation and reciprocal inhibition. It asks for which coupling strengths a Hopf bifurcation from the symmetric fusion equilibrium to rivalry between the two derived patterns, which the network did not learn, can be stable.

**Model.** Four nodes $ij \in \{11, 21, 12, 22\}$ each carry an activity $x_{ij}^E$ and a fatigue variable $x_{ij}^H$. The network uses equal inputs $I$, a nondecreasing gain function $G$, learned-pattern excitation $w > 0$, lateral excitation $\delta \ge 0$, reciprocal inhibition $\beta > 0$, fatigue strength $g > 0$ and time-scale ratio $\varepsilon \in (0,1)$. The network is

$$\varepsilon \dot x_{11}^E = -x_{11}^E + G\big(I + w x_{22}^E + \delta x_{12}^E - \beta x_{21}^E - g x_{11}^H\big),$$

$$\varepsilon \dot x_{21}^E = -x_{21}^E + G\big(I + w x_{12}^E + \delta x_{22}^E - \beta x_{11}^E - g x_{21}^H\big),$$

$$\varepsilon \dot x_{12}^E = -x_{12}^E + G\big(I + w x_{21}^E + \delta x_{11}^E - \beta x_{22}^E - g x_{12}^H\big),$$

$$\varepsilon \dot x_{22}^E = -x_{22}^E + G\big(I + w x_{11}^E + \delta x_{21}^E - \beta x_{12}^E - g x_{22}^H\big),$$

$$\dot x_{ij}^H = x_{ij}^E - x_{ij}^H \quad \text{for each node } ij.$$

So $\{11, 22\}$ and $\{21, 12\}$ are the two **learned patterns** (joined by $w$). The pairs $11 \leftrightarrow 12$ and $21 \leftrightarrow 22$ are lateral pairs (joined by $\delta$). The pairs $11 \leftrightarrow 21$ and $12 \leftrightarrow 22$ are rival pairs (joined by $\beta$). The **derived patterns** $\{11, 12\}$ and $\{21, 22\}$ were not learned.

**Linearization.** At a fusion equilibrium, every $x_{ij}^E = x_{ij}^H = x_0$, where $x_0 = G(I + (w + \delta - \beta - g)x_0)$. Write $G' = G'(I + (w + \delta - \beta - g)x_0)$. The symmetry splits the Jacobian into four $2 \times 2$ blocks on the isotypic components. Write $J_{\pm\pm}$ for $\varepsilon$ times these blocks. Because $\varepsilon > 0$, this rescaling does not change the signs or zero sets of traces and determinants. The traces are

$$\operatorname{tr} J_{++} = -1 + (w + \delta - \beta)G' - \varepsilon,\quad \operatorname{tr} J_{+-} = -1 - (w + \delta + \beta)G' - \varepsilon,$$

$$\operatorname{tr} J_{-+} = -1 + (\beta + \delta - w)G' - \varepsilon,\quad \operatorname{tr} J_{--} = -1 + (\beta + w - \delta)G' - \varepsilon .$$

A Hopf bifurcation occurs when one trace vanishes with positive determinant. It is stable when all four determinants are positive and the other three traces are negative. Oscillation in $J_{-+}$ alternates the two derived patterns, and this oscillation is **derived-pattern rivalry**.

**Proposition.** Stable Hopf bifurcation to derived-pattern rivalry requires $\beta > w$ and $\delta > w$. Together with $g > \delta - w + \beta$ and $G' > 1/(\delta - w + \beta)$ these conditions are sufficient, and the bifurcation occurs at $\varepsilon = -1 + (\delta - w + \beta)G' > 0$.

## Expansion

The network is invariant under a symmetry group that permutes nodes and preserves each coupling type. So its linearization at the symmetric fusion state is block diagonal on the group's isotypic components. Each block is the $2 \times 2$ activity-fatigue system with an effective coupling, an eigenvalue of the connectivity matrix of the form $\pm w \pm \delta - \beta$. Requiring the trace of $J_{-+}$ to vanish fixes $\varepsilon$. Substituting this value into the other traces gives the necessary inequalities, and positivity of the determinants gives the sufficient ones. Derived-pattern rivalry needs lateral coupling stronger than learned-pattern excitation. This is why adding lateral connections, inspired by cortical architecture, lets the model reproduce interocular-grouping percepts observed in rivalry experiments.

## Sources

- C. O. Diekman, M. Golubitsky, Y. Wang, "Derived patterns in binocular rivalry networks", Journal of Mathematical Neuroscience 3 (2013) 6, Proposition 3 (Sect. 4.5), <https://doi.org/10.1186/2190-8567-3-6> (PMC3698087).
