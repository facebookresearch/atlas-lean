# Segment exchange of a circular genome

Read from position `s`, the circle is cut into
consecutive segments `X`, `P` and `Y` of `x`, `p` and `y` regions and the rest `Q`, and
`segPerm s x p y fx fy` reassembles them as `Y' P X' Q`: `X'` is `X` inverted, in order and
orientation, when `fx` and `X` otherwise, and likewise `Y'` with `fy`.
