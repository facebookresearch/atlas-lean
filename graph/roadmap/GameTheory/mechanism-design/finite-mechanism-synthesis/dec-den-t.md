# Dec Den T

Decode a denominator: decode a bit list, then scan it for a set bit, charging one tick per
bit examined up to and including the first `true` (every bit if there is none); reject unless
its value is positive.
