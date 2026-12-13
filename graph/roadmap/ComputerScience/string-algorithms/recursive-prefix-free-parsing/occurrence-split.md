# Occurrence split

For positive width and a deterministic word rule, the scan from a row context in the
padded text splits the phrase occurrences into earlier phrases, an owning phrase ending with
the proper context suffix, and exactly the subsequent phrases returned by the scan. Indices
past the text denote its terminal context. Repeated phrases remain separate occurrences.
