# Contract

A contract: `ℝ → EReal`, the transfer from the agent to the principal for
each period-2 action, with `⊤` standing for an excluded action. This is an
unrestricted function, so it also allows `⊥` values and inputs outside
`[0, 1]`; `IsMenuFeasible` imposes the model's transfer restrictions (no `⊥`)
for types and actions in `[0, 1]`.
