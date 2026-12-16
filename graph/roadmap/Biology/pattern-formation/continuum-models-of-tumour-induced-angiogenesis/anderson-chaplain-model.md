# Anderson Chaplain Model

The nondimensional Anderson–Chaplain chemotaxis–haptotaxis model of angiogenesis.
The missing data is the solution predicate specified by the displayed equivalence, rather
than a claim that solutions exist. The fields `n`, `c`, and `f` are endothelial tip-cell
density, tumour angiogenic factor (TAF), and extracellular fibronectin, respectively.
All seven kinetic and transport parameters are positive.

A triple of fields (n, c, f) satisfies the model when, for t > 0 at every point of Ω, ∂n/∂t = DΔn −
∇·(χ(c) n∇c) − ∇·(ρ n∇f), ∂f/∂t = βn − γnf and ∂c/∂t = −ηnc, with χ(c) = χ/(1 + αc); when the
no-flux condition ν · (D∇n − χ(c) n∇c − ρ n∇f) = 0 holds on the boundary for t > 0; and when the
initial conditions n(·, 0) = n₀, c(·, 0) = c₀ and f(·, 0) = f₀ hold on the closure of Ω. The spatial
dimension d is 1 or 2; Ω is a nonempty bounded open set, the parent vessel and the tumour are points
of its boundary, and the initial profiles are nonnegative on its closure.

The cell equation combines random motility, chemotaxis up TAF gradients with sensitivity
`χ / (1 + α * c)`, and haptotaxis up fibronectin gradients. Fibronectin is produced at rate
`β * n` and bound or degraded at rate `γ * n * f`; TAF is consumed at rate `η * n * c`.
TAF has no diffusion term: an initially established TAF profile is assumed, and diffusion
during migration is neglected. This is a modelling assumption about the equations.

This classical formulation uses nonnegative fields with spatial `C²` extensions at the
closure of the bounded open domain. Temporal derivatives are required at positive times.
Each field is continuous in time at zero from the right on the closure, so the prescribed
initial profiles are attained by the positive-time evolution.
Boundary normal data consists of unit vectors nonpositive on every inward tangent
direction of the closed domain. At a smooth boundary these are the usual outward unit
normals; at a corner this allows a choice from the outward normal cone. The existence
of the supplied normal data is an explicit geometric assumption.

For the qualitative initial profiles, `hc₀` places a TAF maximum at the tumour and `hn₀`
places a cell-density maximum at the parent vessel. The strict contrasts `hn₀peak` and
`hc₀peak` require cell density to be greater at the parent vessel than at the tumour,
and TAF concentration to be greater at the tumour than at the parent vessel. These
exclude uniform cell and TAF profiles without assigning a quantitative concentration
width. The uniform branch of `hf₀` specializes "roughly uniform" to an exactly constant
profile; its other branch places a fibronectin maximum at the parent vessel. No numerical
tolerance or exact support is imposed.

## Sources

- A. R. A. Anderson and M. A. J. Chaplain, "Continuous and discrete mathematical models of tumor-induced angiogenesis", Bulletin of Mathematical Biology 60 (1998), https://doi.org/10.1006/bulm.1998.0042; J. A. Flegg, S. N. Menon, H. M. Byrne et al., "A current perspective on wound healing and tumour-induced angiogenesis", Bulletin of Mathematical Biology (2020), §3, https://doi.org/10.1007/s11538-020-00696-0.
