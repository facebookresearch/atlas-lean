# Specification Property

The set `M ∩ L` of runs of a state machine with initial states `F`, next-state relation `N`,
and supplementary runs `L`: the machine behaviors `Cslib.LTS.MachineBehavior N F` intersected
with `L`. Here `L` is an arbitrary set of infinite runs; it is a supplementary property in the
paper's sense only under the stutter-invariance hypothesis of `refinementMapping_implements`.
