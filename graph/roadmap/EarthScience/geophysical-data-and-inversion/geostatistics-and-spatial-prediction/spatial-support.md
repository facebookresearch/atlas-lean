# Spatial Support

For a quantity that averages linearly, a finite observation support gives the weighted sum
of field values. A single site with fraction one recovers a point observation. Equal-volume
pieces use equal fractions; a volume average of unequal-volume pieces uses their volume
fractions. The equal-volume case requires a nonempty family, and the volume-fraction case
requires nonnegative volumes with positive total volume.

Sites and fractions are fixed independently of the outcome: they describe the material
measured, rather than prediction weights to be chosen later. All displayed equalities hold as
functions of outcomes. The source's "Discretization" section averages an evenly spaced
`n × n` grid with weight `1/n²` at every node; the theorem allows any finite normalized
nonnegative weights.

[discretization]: https://geostatisticslessons.com/lessons/discretization
[rossiter]: https://www.css.cornell.edu/faculty/dgr2/_static/files/distance_ed_geostats/ov5.pdf

## Sources

- [*Choosing the Discretization Level for Block Property Estimation*][discretization], sections "Discretization" and "Composite Size"; D. G. Rossiter, [*An introduction to applied geostatistics*, Lecture 5][rossiter], sections "Topic: Block Kriging" and "Integration of semivariances for block kriging".
