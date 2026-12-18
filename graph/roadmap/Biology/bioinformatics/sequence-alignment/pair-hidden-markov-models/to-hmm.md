# To HMM

The model of the parameter `θ`: the path chain starts from `PairState.stationaryDist θ.trans`
and moves with `θ.trans`, and the emission weights are `θ.h`, `θ.hCtx`, `θ.f` and `θ.g`.
