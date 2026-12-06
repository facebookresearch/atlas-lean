# Is Sampler

Posterior-targeting birth–death sampling. The accepted birth/death kernel `B` uses
proposal `Q` and acceptance probability `a`; `G` then updates labels and parameters at fixed
count. A lower assigned-component density gives at least as much birth proposal mass. The
complete iteration `K` converges in total variation from every valid start, without a rate.
