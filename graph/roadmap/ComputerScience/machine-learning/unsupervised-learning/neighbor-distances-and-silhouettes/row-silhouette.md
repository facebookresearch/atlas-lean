# Row Silhouette

Row silhouette `(b − a) / max a b`: `a` is the mean distance to the *other indices* with
label `label p`, and `b` the minimum, over other occupied labels, of the mean distance to that
label's members. A singleton, a sole occupied label, and `a = b = 0` each give zero.
