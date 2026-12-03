# Triple Weight

The weight of the bits `b`, `y`, `z` of the base, left and right samples at thresholds `a`,
 `q`, `r` in the paired triple coupling: `bitWeight a b * overlapWeight q r y z` in mode `before`
 (left and right share a label), `overlapWeight a q b y * bitWeight r z` in mode `flip` (base and
 left share a label) and `tripleOverlapWeight a q r b y z` in mode `after` (one shared label).
