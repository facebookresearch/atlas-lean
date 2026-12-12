# The closed-form score is a conditional expectation under the fair law

For every partial
assignment `p`, `cutScore G w p` is the conditional expected cut weight of an assignment drawn
from the fair law `fairLaw V` (independent fair coins at the vertices), given the event that every
bit fixed by `p` takes its value. Under another law the conditional expectation can differ: with
nothing fixed, a unit edge scores `1 / 2`, but a law supported on constant assignments gives it
expected cut weight `0`.
