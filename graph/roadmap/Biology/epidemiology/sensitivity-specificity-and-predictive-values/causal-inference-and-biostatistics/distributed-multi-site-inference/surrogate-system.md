# Surrogate System

Data for the surrogate-score construction with `K` sites of `n` observations in `Y`, parameter
dimension `d` and shared dimension `p`; no constraints are imposed here. It consists of: a
pooled log-likelihood and a pooled score of all sites' data, as functions of the shared
parameter and the site nuisance parameters; for each site, an information matrix and an
efficient score; a tilted score; for each site, a tilted Hessian built from reference-site data;
a local score of one site's data; a plug-in score, its empirical mean, and a surrogate score
built from reference-site data, initial estimates and uploaded site scores; an initial shared
vector; initial-estimate, upload and broadcast messages, each a list of reals, and a round
transcript, a list of lists of reals; and a predicate on algorithm traces.
