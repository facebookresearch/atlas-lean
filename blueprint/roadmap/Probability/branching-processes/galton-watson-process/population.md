# Population

The **population process** with rates `Λ`: the set of labels alive at time `t`, started
from the single individual `[]`, built from the steps `ω` by the jump–hold construction with
holding rates `holdRate Λ` (`JumpHold.path`). At and after an explosion time, if the jump times
accumulate, the path takes the junk value `{[]}` of `JumpHold.path`; Cheek (2022, §2.2) notes
that his Assumption 2.1, a uniformly bounded second moment of the offspring rates
(`IsGeneralizedLogistic`), rules explosion out.
