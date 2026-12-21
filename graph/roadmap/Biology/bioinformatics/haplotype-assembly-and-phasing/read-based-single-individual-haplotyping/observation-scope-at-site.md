# Observation scope at site

For read data with nonempty covered rows and errors in `[0,1)`, if read `i` shows an
allele at site `j`, the full scope of its observation factor is in the cluster **at `j`**.
Derived here from Kuleshov (2014), §4.3, Lemma 1, using the interval span of the read.
