# Crossing Point

Compute the proper crossing of two nonvertical segments, if any. Equal slopes have no
proper crossing. Otherwise the line intersection has abscissa `(b₂ - b₁) / (m₁ - m₂)`,
where `m` is slope and `b` is height at zero. Both abscissa intervals are tested strictly;
endpoint coincidences and collinear overlaps are not reported.
