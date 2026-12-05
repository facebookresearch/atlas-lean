# Generated step closure

Start after a specification suspension trace `w`, with an implementation state
   reachable after `w` and a test generated from the specification residual after `w`.
   Assuming the implementation's outputs are included in the specification's after every
   specification suspension trace, every state-test pair reachable from that start admits
   a continuation `w'` such that `w ++ w'` is still a specification suspension trace,
   the implementation residual after `w ++ w'` contains the pair's state, and the
   specification residual after `w ++ w'` generates the pair's remaining test.
