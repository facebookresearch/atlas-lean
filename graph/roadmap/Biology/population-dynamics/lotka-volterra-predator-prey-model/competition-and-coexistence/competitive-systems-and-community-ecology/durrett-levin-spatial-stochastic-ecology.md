# Durrett–Levin spatial stochastic ecology framework

This node covers R. Durrett and S. A. Levin's comparison (1994) of how discrete individuals and explicit space change ecological predictions, together with the rigorous results on spatial competition of R. Durrett and C. Neuhauser (1994) and C. Neuhauser and S. W. Pacala (1999). Durrett and Levin compared four modelling approaches: mean-field ordinary differential equations, in which every individual interacts with every other with equal probability; patch models, which group discrete individuals into patches without further spatial structure; reaction–diffusion equations, with infinitesimal individuals distributed in space; and interacting particle systems on $\mathbb{Z}^d$ (such as the spatial Lotka–Volterra / multitype contact process), in which discrete individuals interact and reproduce within a lattice neighbourhood of range $R$. Their contrasts are heuristic and numerical rather than theorems. Where the mean-field ODE is bistable (two stable monomorphic equilibria, so initial densities decide the winner), the spatial models instead select the species whose invasion front advances, as given by the sign of the wave speed. In cyclic and hawk–dove interactions, the stochastic models with discrete individuals coexist or go extinct in parameter regions different from those of the differential equations. They also show that the reaction–diffusion limit of a particle system can behave differently from a mean-field equation with diffusion terms added. Durrett and Neuhauser proved that, under fast stirring, such particle systems converge to reaction–diffusion equations, and used the limit to obtain rigorous results such as the selection, in the bistable case, of the species favoured by the sign of the wave speed. Neuhauser and Pacala proved that local intraspecific clustering narrows coexistence zones in the spatial Lotka–Volterra model relative to classical mean-field criteria.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Construction of the spatial Lotka–Volterra / multitype contact interacting particle system on $\mathbb{Z}^d$ and its fast-stirring hydrodynamic limit to the reaction–diffusion PDE (Durrett–Neuhauser, 1994).
2. The bistable regime in the fast-stirring limit (Durrett–Neuhauser, 1994): the species favoured by the sign of the reaction–diffusion wave speed takes over from initial configurations that give it positive density on large boxes, the rigorous counterpart of Durrett and Levin's heuristic comparison.
3. Comparison of the spatial coexistence phase diagram (Neuhauser–Pacala, 1999) against the classical mean-field Lotka–Volterra coexistence condition.

## Sources

- R. Durrett and S. A. Levin, "The importance of being discrete (and spatial)", *Theoretical Population Biology* 46 (1994), 363–394.
- R. Durrett and C. Neuhauser, "Particle systems and reaction-diffusion equations", *The Annals of Probability* 22 (1994), 289–333.
- C. Neuhauser and S. W. Pacala, "An explicitly spatial version of the Lotka–Volterra model with interspecific competition", *The Annals of Applied Probability* 9 (1999), 1226–1259.
