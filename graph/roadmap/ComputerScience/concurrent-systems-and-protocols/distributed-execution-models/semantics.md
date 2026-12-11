# Semantics

Operational semantics of a lossy channel system with initial control state `s₀` and
transition table `δ`. The initial global state is `s₀` with every channel empty. A step either
sends `m` on `c` along a send transition of `δ`, appending `m` at the tail of channel `c`;
receives `m` from `c` along a receive transition of `δ`, removing `m` from the head of channel
`c`; loses one message anywhere in one channel without changing the control state; or performs
an action transition of `δ` without changing the channels. A computation is an infinite
sequence of global states that starts at the initial state and at each step either takes a
step or, at a state with no step, repeats it. The outer label `none` denotes send, receive or
loss; `some none` denotes `τ`, and `some (some a)` denotes the visible action `a`.
