# Region

The two fluid regions at time `t`, inside the outer domain: the intracellular region (index
`0`), `g.domain ∩ {x | g.membraneLevel t x < 0}`, and the extracellular region (index `1`),
`g.domain ∩ {x | 0 < g.membraneLevel t x}`.
