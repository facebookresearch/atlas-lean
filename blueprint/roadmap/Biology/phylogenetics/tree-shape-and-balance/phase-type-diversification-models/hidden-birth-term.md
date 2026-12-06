# Hidden Birth Term

Contribution of exactly `n` hidden births along the retained lineage over length `z`,
ending at age `x`. A first birth at elapsed time `s` has density `b * noEvent b d s`;
either daughter may be retained, while the other has no descendants after `x + z - s`.
Independent extinct daughter trees are integrated out by Kendall's `extinctionProb`.
The probability interpretation uses `b > 0`, `d ≥ 0` and `x,z ≥ 0`.
