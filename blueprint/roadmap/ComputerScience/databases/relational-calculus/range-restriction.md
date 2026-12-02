# Range Restriction

Push negations, then compute local range restrictions using the conjunction closure and
quantifier checks above. `none` means a quantified variable lacked a local restriction; it is
not a successful empty set. The computation uses no database, value equality, or semantic oracle.
