# Exp3's estimate is importance weighting

For every real `γ`, each round adds to the
estimated cumulative reward of arm `j` the importance-weighted estimate of `j`
(`importanceEstimate`) for the arm drawn in that round, its observed reward, and the vector
`exp3Prob γ` at the start of the round. For `γ ∈ (0, 1]` that vector is Exp3's sampling
distribution (`exp3_apply_toReal`).
