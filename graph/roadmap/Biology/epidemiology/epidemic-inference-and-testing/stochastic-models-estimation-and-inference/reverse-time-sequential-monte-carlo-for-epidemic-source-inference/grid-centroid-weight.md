# Grid Centroid Weight

The source's grid weight with the other labels frozen in `J`.
The signs of `sum - card * coordinate` are the signs of mean coordinate minus candidate
coordinate when `J` is nonempty. Up and right increase the respective coordinates.
The exponent is `-(up - down) * d_vert - (right - left) * d_horiz`, using integer
neighbor indicators and signs. Missing neighbors contribute zero; the empty set gives weight one.
