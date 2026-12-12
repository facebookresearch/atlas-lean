# Trace semantics of a program relation

The trace semantics of a program relation `step` with
termination test `terminated`: environment steps keep the control and change the state arbitrarily;
computations are nonempty lists whose consecutive configurations are related by `step` or an
environment step; `assum pre R` holds the computations starting in `pre` whose environment steps lie
in `R`; `comm G post` holds those whose `step` transitions lie in `G` and whose final configuration,
if terminated, has its state in `post`; and `satisfies P pre R G post` holds when every computation
from control `P` in `assum pre R` lies in `comm G post`.
