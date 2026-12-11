# Reporting and live slots of the Bentley–Ottmann reference sweep

For `n` closed real
line segments in general position (no vertical segment, no endpoint on another segment,
no triple intersection, and distinct endpoint or intersection points having distinct
abscissas), the sweep emits each intersection exactly once in increasing abscissa order.
The execution extracts `2 * n + m` events, where `m` is the number of reported intersections.
Every reachable state uses at most `4 * n` status and queue slots, excluding the reports
consumed by the caller. This is a property of the list-based reference sweep; no running-time
bound or space bound for a caller's output buffer is stated.

The sweep is due to Bentley and Ottmann (<https://doi.org/10.1109/TC.1979.1675432>); the
linear-space modification is due to Brown (<https://doi.org/10.1109/TC.1981.6312179>).
The event rules follow Mount, *CMSC 754: Computational Geometry*, Spring 2020, Lecture 4,
pp. 25–29, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>.
