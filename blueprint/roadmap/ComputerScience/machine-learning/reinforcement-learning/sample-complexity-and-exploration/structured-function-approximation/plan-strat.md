# Plan Strat

A planner strategy with perfect recall: given the time, the full
state-action history, the records of all earlier calls, the current feature and
the current call's transcript so far, a law over the next move. Earlier
transcripts and features persist across calls, and randomness may correlate
through them. The MDP enters only through the responses in the transcripts.
