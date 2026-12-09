# Start of Jarvis's march

On an empty list, return `(0, 0)`. Otherwise scan for the
point of least y-coordinate, breaking ties by least x-coordinate; this is $p_1$, the lowest
point, which is a vertex of the convex hull. The scan uses comparisons only.
