# Bayes Feasible

Feasibility of the Bayesian linear program for the joint prior `p`: at every report profile
the outcome coordinates are nonnegative and sum to one (payments are signed), and for every
bidder and true type the unnormalized, `p`-weighted sums over that type's slice of the
deviation-minus-truth rows and of the negative truthful utility rows are at most zero. A profile
of prior mass zero contributes nothing to these sums. The objective is to maximize `revenueRow`.
