# Table Flanks

For any DNA vertex-state table `t` and word-side pair `a`, report true if this side is
`multi`, or if it is `single b` and the side reached by `b` is `multi`. An unvisited side
reports false. The lookup implements Khan and Patro (2021), §§4.2–4.3 and 4.6.
