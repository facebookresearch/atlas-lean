# FTL regret is at most the cost of leader changes

The regret of FTL against any fixed
action is at most `∑_{t < T} (loss t (a t) - loss t (a (t + 1)))`. This is
`FollowTheRegularizedLeader.be_the_leader` with the zero regularizer.
