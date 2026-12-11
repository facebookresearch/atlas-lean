# Routing protocols

In distance-vector routing, neighbors exchange only their estimates of distances. After a link fails, two nodes can then route through each other and raise their estimates without bound, counting to infinity; when an alternative path of large cost exists, the same effect delays convergence. RIP limits the count by treating 16 hops as infinity. Split horizon and poison reverse prevent the count between two nodes but not around longer loops; hold-down timers and path information in advertisements are other mitigations (A. C. Snoeren, Distance-vector Routing, Lecture 13 of CSE 123, UC San Diego, Fall 2010, slides 13 to 18).

- [Distance-vector round](step.md)
- [Count-to-infinity in distance-vector routing](count-to-infinity-in-distance-vector-routing.md)
- [Split horizon and poison reverse in distance-vector routing](split-horizon-and-poison-reverse.md)
- [Asynchronous distributed iterations](asynchronous-distributed-iterations/README.md)
- [Stable paths problem](stable-paths-problem/README.md)
- [Suppressing an index of a dispute wheel](suppress.md)
- [Minimal dispute wheel](is-minimal.md)
- [Sub-wheel](is-sub-wheel.md)
