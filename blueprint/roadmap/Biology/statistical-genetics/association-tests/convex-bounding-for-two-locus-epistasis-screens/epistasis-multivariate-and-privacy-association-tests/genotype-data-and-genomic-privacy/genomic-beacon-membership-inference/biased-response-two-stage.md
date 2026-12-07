# Two-stage biased randomized response

With probability `b` report the true bit `x`;
otherwise run the one-stage device `biasedResponseOneStage b x` again, so the second
trial reports `x` with probability `b` and its negation with probability `1 - b`.
Weights are totalized as in `biasedResponseOneStage`; the device is a probability
measure for `0 ≤ b ≤ 1`.
