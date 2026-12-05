# Direct Work

Work of taking the dose covariance, then evaluating every entry of the double
contraction directly: two multiplications and an addition for each pair of dose indices.
This is the source's unoptimized `p² n²` contraction, with no intermediate matrix product.
