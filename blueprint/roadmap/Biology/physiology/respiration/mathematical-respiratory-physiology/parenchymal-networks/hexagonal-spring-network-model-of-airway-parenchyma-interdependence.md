# Hexagonal spring network model of airway–parenchyma interdependence

The parenchyma around an airway is a square planar network, of side $L > 0$, of hexagonally arranged springs joined at pin
joints, each hexagon standing for the cross-section of an alveolus; the nodes on the outer boundary are fixed. An airway
of baseline diameter $D$, with $0 < D < L$, is formed at the centre by a roughly circular loop of springs (the airway wall), with the nodes
and springs inside it removed. Each spring has a zero-load length smaller than its initial length, and the baseline
configuration is the static force equilibrium of the whole network. A spring with extension $x$ from its zero-load length
has stiffness

$$E = \frac{dF}{dx} = k \quad \text{(linear springs)}, \qquad \text{or} \qquad E = k + 2b\,|x| \quad \text{(nonlinear springs)},$$

with constants $k > 0$ and $b \ge 0$. Airway contraction is imposed by decreasing the zero-load lengths of the airway-wall springs in small steps
until a target reduction of airway area is reached, the network being re-equilibrated at each step. For a parenchymal
point at distance $r$ from the airway centroid after contraction, its normalized displacement is $\Delta r / \Delta r_{max}$,
where $\Delta r$ is its displacement and $\Delta r_{max} \ne 0$ the average displacement of the airway wall, and its
normalized distance is $r/D$ (the conditions $L > 0$, $0 < D < L$ and $\Delta r_{max} \ne 0$ are page restrictions).

## Remarks

Background from the source, not part of the definition.

In the source $b/k = 10$ and $k$ is $100$ times larger in the airway wall than in the parenchyma.

The source
computes the additional stresses caused by contraction as if the initial configuration were unstressed, which, by
superposition, gives the same normalized stresses and strains as the prestressed network when the springs are linear.

The source compares this network with a triangular spring network and a linear elastic continuum of the
same dimensions, for which the normalized radial displacement $X$ as a function of $Y = r/D$ has the form
$X = A/Y + B\,Y$ with constants $A$ and $B$.

## Depends on

## Proof depends on

## Sources

- B. Ma and J. H. T. Bates, "Continuum vs. spring network models of airway-parenchymal interdependence", *Journal of Applied Physiology* 113(1) (2012), 124–129, <https://doi.org/10.1152/japplphysiol.01578.2011>; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC3404829/>), Methods, "Computational modeling" ("HSN model": geometry, prestressed equilibrium, Equations 1–2 for linear and nonlinear springs, stiffness ratios, contraction by reducing zero-load lengths, the superposition remark on the unstressed initial configuration, solution by successive relaxation; "Triangular spring network model"; "Continuum model"; normalized displacement and distance; Equation 3, the continuum form quoted from earlier analysis by Wilson). The equilibrium is computed numerically; the paper's findings that stresses and displacements in the hexagonal network propagate substantially farther from the airway than in the triangular network or the continuum, and that spring nonlinearity has no important effect on the normalized fields, are numerical results and are not stated here.
